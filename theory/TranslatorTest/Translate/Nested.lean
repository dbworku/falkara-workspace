module

meta import Translator.Translate
import Translation.Rules
import TranslatorTest.Fixture.Nested
import all TranslatorTest.Fixture.Nested

/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let file ← Translator.fileOf `Fixture `Fixture `TranslatorTest.Fixture.Nested
  let some rf := (file.splitOn "export const recordFold = ").getLast? | return false
  let rfBody := (rf.splitOn "export const sums").headD ""
  return rfBody.contains "while (" && rfBody.contains "let $k0_s_1_1 =" && !rfBody.contains "counts(" &&
    !rfBody.contains " as const" && file.contains "export const sums" && file.contains "export const counted" &&
    (file.splitOn "for (").length ≥ 4 && file.contains "export const adjusted" && !file.contains "(() =>" &&
    file.contains "export const decoded" && !file.contains "const decoder =" &&
    file.contains "export const q11Dense" && file.contains "export const q11Scatter" &&
    !file.contains "_pair" && file.contains "ArrayBuffer.isView" && file.contains "'resizable'" &&
    file.contains "Number.isSafeInteger" && file.contains "_marks" &&
    file.contains ": Uint32Array | undefined = undefined" && !file.contains "]!" && !file.contains "if (true)"
