import ParquetSpec.SqlParser

open ParquetSpec

private def testCatalog : SqlCatalog :=
  { tables :=
      [ ("t",
          { columns := ["id", "name", "score"],
            rows :=
              [ [.int 1, .text "a", .float 2.0],
                [.int 2, .text "b", .null],
                [.int 3, .text "c", .float 1.5] ] }) ] }

private def checkCsv (sql : String) (expected : String) : Bool :=
  match parseSql sql with
  | .error _ => false
  | .ok q =>
      match executeSelect testCatalog q with
      | .error _ => false
      | .ok relation => renderCsv relation == expected

private def checkJsonl (sql : String) (expected : String) : Bool :=
  match parseSql sql with
  | .error _ => false
  | .ok q =>
      match executeSelect testCatalog q with
      | .error _ => false
      | .ok relation => renderJsonLines relation == expected

private def parseFails (sql : String) : Bool :=
  match parseSql sql with
  | .error _ => true
  | .ok _ => false

#guard checkCsv "SELECT 1 + 2 * 3 AS answer" "answer\n7\n"
#guard checkCsv "SELECT name FROM t WHERE id >= 2 ORDER BY id" "name\nb\nc\n"
#guard checkCsv "SELECT name, score FROM t ORDER BY score ASC" "name,score\nc,1.5\na,2\nb,\n"
#guard checkCsv "SELECT name, score FROM t ORDER BY score DESC" "name,score\nb,\na,2\nc,1.5\n"
#guard checkCsv "SELECT DISTINCT name FROM t ORDER BY name" "name\na\nb\nc\n"
#guard checkCsv "SELECT name FROM t WHERE name LIKE 'a%' OR id IN (3)" "name\na\nc\n"
#guard checkJsonl "SELECT name, score FROM t WHERE score IS NOT NULL ORDER BY id LIMIT 2"
  "{\"name\":\"a\",\"score\":2}\n{\"name\":\"c\",\"score\":1.5}\n"
#guard checkCsv "SELECT COUNT(*) AS n, SUM(id) AS total FROM t" "n,total\n3,6\n"
#guard parseFails "SELECT FROM t"
#guard parseFails "SELECT name FROM t WHERE"
