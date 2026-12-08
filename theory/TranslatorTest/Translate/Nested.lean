module

meta import Translator.Translate
import Translation.Rules
import TranslatorTest.Fixture.Nested
import all TranslatorTest.Fixture.Nested

/-! # Nested folds retain lexical scope and lower without a function boundary. -/

/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let file ← Translator.fileOf `Fixture `Fixture `TranslatorTest.Fixture.Nested
  return file.contains "export const sums" && file.contains "export const counted" &&
    (file.splitOn "for (").length ≥ 4 && file.contains "export const adjusted" && file.contains "while (" && !file.contains "(() =>" &&
    file.contains "export const decoded" && !file.contains "const decoder ="
