/-
The source assertion language a C contract is written in: byte ranges, exact
byte contents, typed loads, allocation liveness, write permission, pure facts,
and separating conjunction. Each assertion carries the finite footprint it
speaks about, so a contract can state a frame and a scenario can check
separation.

The membership predicates are over the logical heap `Sealean.Mem`, not over a
target machine: an assertion says what a C program may observe about its
objects.
-/

import Sealean.Contracts.Footprint
import Sealean.Core.Mem
import Sealean.Semantics.Eval

namespace Sealean.Contracts

open Sealean

/-- A byte is initialized when it holds a defined cell. -/
def cellInitialized (m : Mem) (b : Block) (o : Offset) : Prop :=
  ∃ v, m.cell? b o = some v ∧ v ≠ .undef

/-- A memory assertion: a footprint and a predicate on the heap. -/
structure Assertion where
  fp : Footprint
  holds : Mem → Prop

namespace Assertion

/-- The block is live. -/
def allocated (b : Block) : Assertion where
  fp := Footprint.empty
  holds := fun m => (m.block? b).isSome

/-- Every byte of the range is initialized. -/
def initialized (b : Block) (o : Offset) (len : Nat) : Assertion where
  fp := Footprint.range b o len
  holds := fun m => ∀ i, i < len → cellInitialized m b (o + i)

/-- Every byte of the range is writable. -/
def writable (b : Block) (o : Offset) (len : Nat) : Assertion where
  fp := Footprint.range b o len
  holds := fun m => m.writable b o len = true

/-- The range holds exactly these bytes. -/
def bytes (b : Block) (o : Offset) (bs : List UInt8) : Assertion where
  fp := Footprint.range b o bs.length
  holds := fun m =>
    ∀ i (h : i < bs.length), m.cell? b (o + i) = some (.byte (bs.get ⟨i, h⟩))

/-- A typed load of `c` at `(b, o)` yields exactly `v`. -/
def pointsTo (b : Block) (o : Offset) (c : Chunk) (v : Val) : Assertion where
  fp := Footprint.range b o c.size
  holds := fun m => m.load c b o = .ok v

/-- A pure fact: no memory requirement. -/
def pure (φ : Prop) : Assertion where
  fp := Footprint.empty
  holds := fun _ => φ

/-- Separating conjunction: the footprints are disjoint and both hold. -/
def star (P Q : Assertion) : Assertion where
  fp := P.fp.union Q.fp
  holds := fun m => P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp

theorem allocated_fp (b : Block) : (allocated b).fp = Footprint.empty := rfl

theorem initialized_fp (b : Block) (o : Offset) (len : Nat) :
    (initialized b o len).fp = Footprint.range b o len := rfl

theorem writable_fp (b : Block) (o : Offset) (len : Nat) :
    (writable b o len).fp = Footprint.range b o len := rfl

theorem bytes_fp (b : Block) (o : Offset) (bs : List UInt8) :
    (bytes b o bs).fp = Footprint.range b o bs.length := rfl

theorem pointsTo_fp (b : Block) (o : Offset) (c : Chunk) (v : Val) :
    (pointsTo b o c v).fp = Footprint.range b o c.size := rfl

theorem pure_fp (φ : Prop) : (pure φ).fp = Footprint.empty := rfl

theorem star_fp (P Q : Assertion) : (star P Q).fp = P.fp.union Q.fp := rfl

theorem mem_star_fp {P Q : Assertion} {l : Loc} :
    l ∈ (star P Q).fp ↔ l ∈ P.fp ∨ l ∈ Q.fp := by
  show l ∈ P.fp.union Q.fp ↔ l ∈ P.fp ∨ l ∈ Q.fp
  exact Footprint.mem_union P.fp Q.fp l

theorem star_fp_closed {P Q : Assertion} (hp : P.fp.Closed) (hq : Q.fp.Closed)
    (hd : P.fp.Disjoint Q.fp) : (star P Q).fp.Closed :=
  Footprint.Closed.union hp hq hd

theorem star_holds_iff {P Q : Assertion} {m : Mem} :
    (star P Q).holds m ↔ P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp :=
  Iff.rfl

theorem pure_mem (φ : Prop) (l : Loc) : l ∉ (pure φ).fp := by
  show l ∉ Footprint.empty
  exact Footprint.mem_empty l

theorem initialized_mem_iff {b : Block} {o : Offset} {len : Nat} {l : Loc} :
    l ∈ (initialized b o len).fp ↔
      l.block = b ∧ o ≤ l.off ∧ l.off < o + len :=
  Footprint.mem_range_iff

theorem pointsto_mem_iff {b : Block} {o : Offset} {c : Chunk} {v : Val} {l : Loc} :
    l ∈ (pointsTo b o c v).fp ↔
      l.block = b ∧ o ≤ l.off ∧ l.off < o + c.size :=
  Footprint.mem_range_iff

theorem extent_initialized (b : Block) (o : Offset) (len : Nat) :
    (initialized b o len).fp.extent = len :=
  Footprint.range_extent b o len

theorem extent_bytes (b : Block) (o : Offset) (bs : List UInt8) :
    (bytes b o bs).fp.extent = bs.length :=
  Footprint.range_extent b o bs.length

theorem extent_pointsTo (b : Block) (o : Offset) (c : Chunk) (v : Val) :
    (pointsTo b o c v).fp.extent = c.size :=
  Footprint.range_extent b o c.size

theorem extent_pure (φ : Prop) : (pure φ).fp.extent = 0 := rfl

theorem extent_star (P Q : Assertion) :
    (star P Q).fp.extent = P.fp.extent + Q.fp.extent :=
  Footprint.extent_union P.fp Q.fp

theorem star_comm {P Q : Assertion} (h : P.fp.Disjoint Q.fp) :
    Footprint.Same (star P Q).fp (star Q P).fp ∧
      ∀ m : Mem, (star P Q).holds m ↔ (star Q P).holds m := by
  constructor
  · show Footprint.Same (P.fp.union Q.fp) (Q.fp.union P.fp)
    exact Footprint.same_union_comm P.fp Q.fp
  · intro m
    show (P.holds m ∧ Q.holds m ∧ P.fp.Disjoint Q.fp) ↔
      (Q.holds m ∧ P.holds m ∧ Q.fp.Disjoint P.fp)
    have hd : Q.fp.Disjoint P.fp := (Footprint.disjoint_comm Q.fp P.fp).mpr h
    constructor
    · rintro ⟨hp, hq, _⟩
      exact ⟨hq, hp, hd⟩
    · rintro ⟨hq, hp, _⟩
      exact ⟨hp, hq, h⟩

end Assertion

/-- Frame: two heaps agree on every byte outside the footprint. -/
def agreesOutside (m m' : Mem) (fp : Footprint) : Prop :=
  ∀ b o, (⟨b, o⟩ : Loc) ∉ fp → m.cell? b o = m'.cell? b o

end Sealean.Contracts
