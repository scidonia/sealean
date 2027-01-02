import ParquetSpec.Int32Spec

namespace ParquetSpec.Int32

structure TestRow where
  name : String
  input : Input
  expected : DecodeResult
deriving Repr, DecidableEq

def exampleBuffer : Buffer :=
  { output := [{ tag := OutputTag.int32, value := 77 }], consumed := 41 }

def frozenTestDomain : List TestRow :=
  [ { name := "zero-empty", input := { count := 0, data := [] },
      expected := .ok { values := [], consumed := 0, rest := [] } },
    { name := "zero-trailing", input := { count := 0, data := [1, 2, 3] },
      expected := .ok { values := [], consumed := 0, rest := [1, 2, 3] } },
    { name := "one-positive", input := { count := 1, data := [1, 0, 0, 0] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := 1 }], consumed := 4, rest := [] } },
    { name := "one-negative", input := { count := 1, data := [255, 255, 255, 255] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := -1 }], consumed := 4, rest := [] } },
    { name := "min-int32", input := { count := 1, data := [0, 0, 0, 128] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := -2147483648 }], consumed := 4, rest := [] } },
    { name := "max-int32", input := { count := 1, data := [255, 255, 255, 127] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := 2147483647 }], consumed := 4, rest := [] } },
    { name := "ordered-mixed", input := { count := 2, data := [1, 0, 0, 0, 255, 255, 255, 255] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := 1 },
        { tag := OutputTag.int32, value := -1 }], consumed := 8, rest := [] } },
    { name := "trailing-bytes", input := { count := 2, data := [1, 0, 0, 0, 2, 0, 0, 0, 9, 8, 7] },
      expected := .ok { values := [{ tag := OutputTag.int32, value := 1 },
        { tag := OutputTag.int32, value := 2 }], consumed := 8, rest := [9, 8, 7] } },
    { name := "negative-count", input := { count := -1, data := [1, 0, 0, 0] }, expected := .reject },
    { name := "excessive-count", input := { count := 4194305, data := [] }, expected := .reject },
    { name := "at-max-truncated", input := { count := 4194304, data := [] }, expected := .reject },
    { name := "truncated-one", input := { count := 1, data := [1, 0, 0] }, expected := .reject },
    { name := "truncated-partial", input := { count := 2, data := [1, 0, 0, 0, 2, 0, 0] }, expected := .reject } ]

theorem frozenTestDomain_checks :
    frozenTestDomain.all (fun row =>
      decide (decodeInt32s row.input = row.expected)) = true := by
  decide

theorem frozenTestDomain_rejections_leave_buffer :
    frozenTestDomain.all (fun row =>
      match row.expected with
      | .reject => decide (applyDecode row.input exampleBuffer = (false, exampleBuffer))
      | .ok _ => true) = true := by
  decide

theorem frozenTestDomain_has_success_and_rejection :
    frozenTestDomain.any (fun row =>
      match row.expected with | .ok _ => true | .reject => false) = true ∧
    frozenTestDomain.any (fun row =>
      match row.expected with | .ok _ => false | .reject => true) = true := by
  decide

end ParquetSpec.Int32
