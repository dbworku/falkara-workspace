module

meta import Translator.Translate
import Translation.Rules
import TranslatorTest.Fixture.RecordFold
import all TranslatorTest.Fixture.RecordFold

/-! # Code generation for a bounded record fold

Exercise the declaration reader and complete module writer so record constructors, callback
closures and tuple literals cannot silently reappear in the body of the named-record fold.
-/

/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let file ← Translator.fileOf `Fixture `Fixture `TranslatorTest.Fixture.RecordFold
  let some body := (file.splitOn "export const recordFold = ").getLast? | return false
  return body.contains "while (" && body.contains "let $k0_s_1_1 =" &&
    !body.contains "counts(" && !body.contains " as const" && !body.contains "(() =>"
