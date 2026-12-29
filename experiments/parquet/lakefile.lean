import Lake
open Lake DSL

package «parquet-spec» where
  fixedToolchain := true

@[default_target]
lean_lib ParquetSpec where
  globs := #[.submodules `ParquetSpec]

lean_exe parquetCheck where
  root := `ParquetSpec.Main

lean_exe parquetSql where
  root := `ParquetSpec.SqlMain
