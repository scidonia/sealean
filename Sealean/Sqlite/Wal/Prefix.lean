/-
The accepted-prefix scan over a caller-supplied list of frames.

`scan` folds `acceptedBy` from a starting `Checksum` through a finite list of
`Frame` values: an accepted frame is prepended to the returned list and the
running pair becomes its checksum candidate; the first rejected frame ends the
scan without being returned and without the tail being inspected. `frameBytes`
is the per-frame checksum contribution, and `headerSeed` is the 24-byte WAL
header prefix folded from the zero pair. `committedFrames` cuts a frame list
after its last commit frame, leaving any trailing non-commit frames to the
caller.
-/

import Sealean.Sqlite.Wal.Spec
import Sealean.Sqlite.Wal.DecoderProof

namespace Sealean.Sqlite.Wal

/-! ## Definitions -/

/-- The bytes a frame contributes to the rolling checksum: the first eight
bytes of its 24-byte frame header, followed by its page. -/
def frameBytes (f : Frame) : Bytes := f.hdr.take 8 ++ f.page

/-- The rolling pair the WAL header seeds: its first 24 bytes folded from the
zero pair. -/
def headerSeed (order : ByteOrder) (wal : Bytes) : Checksum :=
  extend order ⟨0, 0⟩ (wal.take 24)

/-- The result of a prefix scan: the accepted frames and the pair after the
last accepted frame. -/
structure Scan where
  frames : List Frame
  checksum : Checksum
deriving Repr

/-- Fold acceptance through a finite frame list from a starting pair. An
accepted frame extends the result and recurses from its candidate; the first
rejected frame is not returned, the pair stays at the last accepted value, and
the tail is not scanned. -/
def scan (order : ByteOrder) : Checksum → List Frame → Scan
  | previous, [] => ⟨[], previous⟩
  | previous, f :: rest =>
      if acceptedBy order previous f then
        let r := scan order (candidate order previous f) rest
        ⟨f :: r.frames, r.checksum⟩
      else ⟨[], previous⟩

/-- The page bodies of a frame list, in order. -/
def pages (fs : List Frame) : List Bytes := fs.map (fun f => f.page)

/-- A commit frame is one whose decoded database size is nonzero. -/
def isCommitFrame (f : Frame) : Bool := (decodeFrameHeader f.hdr).dbSize != 0

/-- The frames up to and including the last commit frame: the trailing run of
non-commit frames is left off. -/
def committedFrames (fs : List Frame) : List Frame :=
  (fs.reverse.dropWhile (fun f => !isCommitFrame f)).reverse

/-! ## The scan equations -/

theorem scan_nil (order : ByteOrder) (previous : Checksum) :
    scan order previous [] = ⟨[], previous⟩ := rfl

theorem scan_cons_true (order : ByteOrder) (previous : Checksum)
    (f : Frame) (rest : List Frame)
    (h : acceptedBy order previous f = true) :
    scan order previous (f :: rest) =
      ⟨f :: (scan order (candidate order previous f) rest).frames,
        (scan order (candidate order previous f) rest).checksum⟩ := by
  simp [scan, h]

theorem scan_cons_false (order : ByteOrder) (previous : Checksum)
    (f : Frame) (rest : List Frame)
    (h : acceptedBy order previous f = false) :
    scan order previous (f :: rest) = ⟨[], previous⟩ := by
  simp [scan, h]

/-! ## Prefix, take and stop -/

theorem scan_frames_prefix (order : ByteOrder) (previous : Checksum)
    (fs : List Frame) :
    ∃ rest : List Frame, fs = (scan order previous fs).frames ++ rest := by
  have aux : ∀ (fs : List Frame) (previous : Checksum),
      ∃ rest : List Frame, fs = (scan order previous fs).frames ++ rest := by
    intro fs
    induction fs with
    | nil => intro previous; exact ⟨[], rfl⟩
    | cons f rest ih =>
        intro previous
        by_cases h : acceptedBy order previous f = true
        · obtain ⟨tail, htail⟩ := ih (candidate order previous f)
          refine ⟨tail, ?_⟩
          rw [scan_cons_true order previous f rest h]
          show f :: rest =
            f :: ((scan order (candidate order previous f) rest).frames ++ tail)
          exact congrArg (fun l => f :: l) htail
        · have hf : acceptedBy order previous f = false := by simpa using h
          refine ⟨f :: rest, ?_⟩
          rw [scan_cons_false order previous f rest hf]
          rfl
  exact aux fs previous

theorem scan_take_frames (order : ByteOrder) (previous : Checksum)
    (fs : List Frame) :
    (scan order previous fs).frames =
      fs.take (scan order previous fs).frames.length := by
  have aux : ∀ (fs : List Frame) (previous : Checksum),
      (scan order previous fs).frames =
        fs.take (scan order previous fs).frames.length := by
    intro fs
    induction fs with
    | nil => intro previous; simp [scan]
    | cons f rest ih =>
        intro previous
        by_cases h : acceptedBy order previous f = true
        · rw [scan_cons_true order previous f rest h]
          show f :: (scan order (candidate order previous f) rest).frames =
            (f :: rest).take
              (f :: (scan order (candidate order previous f) rest).frames).length
          rw [List.length_cons, List.take_succ_cons]
          exact congrArg (fun l => f :: l) (ih (candidate order previous f))
        · have hf : acceptedBy order previous f = false := by simpa using h
          rw [scan_cons_false order previous f rest hf]
          simp
  exact aux fs previous

theorem scan_stop (order : ByteOrder) (previous : Checksum)
    (fs : List Frame)
    (hshort : (scan order previous fs).frames.length < fs.length) :
    ∃ (f : Frame) (rest : List Frame),
      fs = (scan order previous fs).frames ++ (f :: rest) ∧
      acceptedBy order (scan order previous fs).checksum f = false := by
  have aux : ∀ (fs : List Frame) (previous : Checksum),
      (scan order previous fs).frames.length < fs.length →
      ∃ (f : Frame) (rest : List Frame),
        fs = (scan order previous fs).frames ++ (f :: rest) ∧
        acceptedBy order (scan order previous fs).checksum f = false := by
    intro fs
    induction fs with
    | nil => intro previous h; simp [scan] at h
    | cons f rest ih =>
        intro previous h
        by_cases ha : acceptedBy order previous f = true
        · rw [scan_cons_true order previous f rest ha] at h ⊢
          simp only [List.length_cons] at h
          have hlt :
              (scan order (candidate order previous f) rest).frames.length <
                rest.length := by
            omega
          obtain ⟨g, tail, hsplit, hrej⟩ :=
            ih (candidate order previous f) hlt
          refine ⟨g, tail, ?_, hrej⟩
          show f :: rest =
            f :: ((scan order (candidate order previous f) rest).frames ++ g :: tail)
          exact congrArg (fun l => f :: l) hsplit
        · have hf : acceptedBy order previous f = false := by simpa using ha
          refine ⟨f, rest, ?_, ?_⟩
          · rw [scan_cons_false order previous f rest hf]; rfl
          · rw [scan_cons_false order previous f rest hf]; exact hf
  exact aux fs previous hshort

/-! ## Append, checksum fold and header fold -/

theorem scan_append (order : ByteOrder) (previous : Checksum)
    (xs ys : List Frame)
    (hfull : (scan order previous xs).frames = xs) :
    (scan order previous (xs ++ ys)).frames =
      xs ++ (scan order (scan order previous xs).checksum ys).frames ∧
    (scan order previous (xs ++ ys)).checksum =
      (scan order (scan order previous xs).checksum ys).checksum := by
  have aux : ∀ (xs ys : List Frame) (previous : Checksum),
      (scan order previous xs).frames = xs →
      (scan order previous (xs ++ ys)).frames =
        xs ++ (scan order (scan order previous xs).checksum ys).frames ∧
      (scan order previous (xs ++ ys)).checksum =
        (scan order (scan order previous xs).checksum ys).checksum := by
    intro xs
    induction xs with
    | nil =>
        intro ys previous hfull
        simp [scan]
    | cons f rest ih =>
        intro ys previous hfull
        simp only [List.cons_append]
        by_cases h : acceptedBy order previous f = true
        · have hrest :
              (scan order (candidate order previous f) rest).frames = rest := by
            rw [scan_cons_true order previous f rest h] at hfull
            simpa using hfull
          obtain ⟨hfr, hck⟩ := ih ys (candidate order previous f) hrest
          rw [scan_cons_true order previous f (rest ++ ys) h,
            scan_cons_true order previous f rest h]
          constructor
          · rw [hfr]
          · rw [hck]
        · have hf : acceptedBy order previous f = false := by simpa using h
          rw [scan_cons_false order previous f rest hf] at hfull
          simp at hfull
  exact aux xs ys previous hfull

theorem scan_checksum_fold (order : ByteOrder) (previous : Checksum)
    (fs : List Frame)
    (hmod : ∀ f ∈ (scan order previous fs).frames,
      (frameBytes f).length % 8 = 0) :
    (scan order previous fs).checksum =
      extend order previous ((scan order previous fs).frames.flatMap frameBytes) := by
  have aux : ∀ (fs : List Frame) (previous : Checksum),
      (∀ f ∈ (scan order previous fs).frames, (frameBytes f).length % 8 = 0) →
      (scan order previous fs).checksum =
        extend order previous ((scan order previous fs).frames.flatMap frameBytes) := by
    intro fs
    induction fs with
    | nil => intro previous _; rfl
    | cons f rest ih =>
        intro previous hmod
        by_cases h : acceptedBy order previous f = true
        · rw [scan_cons_true order previous f rest h]
          show (scan order (candidate order previous f) rest).checksum =
            extend order previous
              ((f :: (scan order (candidate order previous f) rest).frames).flatMap
                frameBytes)
          have hmodf : (frameBytes f).length % 8 = 0 :=
            hmod f (by rw [scan_cons_true order previous f rest h]; simp)
          have hmodr :
              ∀ g ∈ (scan order (candidate order previous f) rest).frames,
                (frameBytes g).length % 8 = 0 := by
            intro g hg
            exact hmod g (by rw [scan_cons_true order previous f rest h]; simp [hg])
          rw [ih (candidate order previous f) hmodr]
          rw [List.flatMap_cons]
          rw [extend_append order previous (frameBytes f)
            ((scan order (candidate order previous f) rest).frames.flatMap frameBytes)
            hmodf]
          rfl
        · have hf : acceptedBy order previous f = false := by simpa using h
          rw [scan_cons_false order previous f rest hf]
          rfl
  exact aux fs previous hmod

theorem scan_header_fold (order : ByteOrder) (wal : Bytes)
    (fs : List Frame) (hlen : 24 ≤ wal.length)
    (hmod : ∀ f ∈ (scan order (headerSeed order wal) fs).frames,
      (frameBytes f).length % 8 = 0) :
    (scan order (headerSeed order wal) fs).checksum =
      extend order ⟨0, 0⟩
        (wal.take 24 ++
          ((scan order (headerSeed order wal) fs).frames.flatMap frameBytes)) := by
  rw [scan_checksum_fold order (headerSeed order wal) fs hmod]
  unfold headerSeed
  have hlen8 : (wal.take 24).length % 8 = 0 := by
    rw [List.length_take]
    omega
  rw [extend_append order (⟨0, 0⟩ : Checksum) (wal.take 24)
    ((scan order (extend order ⟨0, 0⟩ (wal.take 24)) fs).frames.flatMap frameBytes)
    hlen8]

/-! ## Observation of an accepted frame -/

theorem scan_observe_accepted (order : ByteOrder) (previous : Checksum)
    (f : Frame)
    (hmagic : orderOfMagic (decodeWalHeader f.wal).magic = some order)
    (haccepted : acceptedBy order previous f = true) :
    (observe previous f).accepted = true ∧
    (observe previous f).pageNo = some (decodeFrameHeader f.hdr).pageNo ∧
    (observe previous f).dbSize = some (decodeFrameHeader f.hdr).dbSize ∧
    (observe previous f).checksum = some (candidate order previous f) := by
  have hacc : accepts previous f = true := by
    rw [accepts_eq_acceptedBy_of_magic (previous := previous) (f := f)
      (order := order) hmagic]
    exact haccepted
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [observe_accepted]
    exact hacc
  · exact (observe_outputs_of_accept previous f hacc).1
  · exact (observe_outputs_of_accept previous f hacc).2
  · exact observe_checksum_of_order previous f hmagic

/-! ## Pages -/

theorem pages_append (xs ys : List Frame) :
    pages (xs ++ ys) = pages xs ++ pages ys := by
  simp [pages]

theorem scan_pages_prefix (order : ByteOrder) (previous : Checksum)
    (fs : List Frame) :
    ∃ rest : List Bytes,
      pages fs = pages (scan order previous fs).frames ++ rest := by
  obtain ⟨rest, hsplit⟩ := scan_frames_prefix order previous fs
  refine ⟨pages rest, ?_⟩
  calc pages fs
      = pages ((scan order previous fs).frames ++ rest) := congrArg pages hsplit
    _ = pages (scan order previous fs).frames ++ pages rest := pages_append _ _

/-! ## The commit boundary -/

theorem isCommitFrame_true_iff_dbSize (f : Frame) :
    isCommitFrame f = true ↔ (decodeFrameHeader f.hdr).dbSize ≠ 0 := by
  simp [isCommitFrame]

theorem committedFrames_suffix_noncommit (fs : List Frame) :
    ∃ trail : List Frame,
      fs = committedFrames fs ++ trail ∧
      ∀ f ∈ trail, isCommitFrame f = false := by
  refine ⟨(fs.reverse.takeWhile (fun f => !isCommitFrame f)).reverse, ?_, ?_⟩
  · have h := List.takeWhile_append_dropWhile
        (p := fun f => !isCommitFrame f) (l := fs.reverse)
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_reverse] at hrev
    simpa [committedFrames] using hrev.symm
  · intro f hf
    have hmem : f ∈ fs.reverse.takeWhile (fun f => !isCommitFrame f) := by
      simpa using hf
    have hpf : (!isCommitFrame f) = true :=
      List.all_eq_true.mp
        (List.all_takeWhile (p := fun f => !isCommitFrame f) (l := fs.reverse)) f hmem
    cases hc : isCommitFrame f with
    | false => rfl
    | true =>
        rw [hc] at hpf
        simp at hpf

theorem committedFrames_last_commit (fs : List Frame) {f : Frame}
    (h : (committedFrames fs).getLast? = some f) :
    isCommitFrame f = true := by
  have hhead : (fs.reverse.dropWhile (fun f => !isCommitFrame f)).head? = some f := by
    simpa [committedFrames] using h
  have hp : (fun g => !isCommitFrame g) f = false := by
    have hx := List.head?_dropWhile_not (fun g => !isCommitFrame g) fs.reverse
    rw [hhead] at hx
    exact hx
  have hp' : (!isCommitFrame f) = false := hp
  cases hc : isCommitFrame f with
  | true => rfl
  | false =>
      exfalso
      rw [hc] at hp'
      simp at hp'

theorem committedFrames_snoc_noncommit (fs : List Frame) (f : Frame)
    (h : isCommitFrame f = false) :
    committedFrames (fs ++ [f]) = committedFrames fs := by
  have hp : (fun g => !isCommitFrame g) f = true := by
    simp [h]
  unfold committedFrames
  rw [List.reverse_append, List.reverse_singleton]
  show ((f :: fs.reverse).dropWhile (fun g => !isCommitFrame g)).reverse =
    (fs.reverse.dropWhile (fun g => !isCommitFrame g)).reverse
  rw [List.dropWhile_cons_of_pos (p := fun g => !isCommitFrame g) hp]

theorem committedFrames_snoc_commit (fs : List Frame) (f : Frame)
    (h : isCommitFrame f = true) :
    committedFrames (fs ++ [f]) = fs ++ [f] := by
  have hp : ¬ (fun g => !isCommitFrame g) f := by
    simp [h]
  unfold committedFrames
  rw [List.reverse_append, List.reverse_singleton]
  show ((f :: fs.reverse).dropWhile (fun g => !isCommitFrame g)).reverse = fs ++ [f]
  rw [List.dropWhile_cons_of_neg (p := fun g => !isCommitFrame g) hp,
    List.reverse_cons, List.reverse_reverse]

theorem committed_pages_decomposition (fs : List Frame) :
    ∃ trail : List Frame,
      fs = committedFrames fs ++ trail ∧
      (∀ f ∈ trail, isCommitFrame f = false) ∧
      pages fs = pages (committedFrames fs) ++ pages trail := by
  obtain ⟨trail, hsplit, htrail⟩ := committedFrames_suffix_noncommit fs
  refine ⟨trail, hsplit, htrail, ?_⟩
  calc pages fs
      = pages (committedFrames fs ++ trail) := congrArg pages hsplit
    _ = pages (committedFrames fs) ++ pages trail := pages_append _ _

end Sealean.Sqlite.Wal
