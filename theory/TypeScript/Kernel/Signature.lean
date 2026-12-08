/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Syntax

/-! # Foreign signatures of checked buffer operations -/

@[expose] public section
namespace Translator.TypeScript

/-- Input values are read in binary64, including the exact widening of binary32 elements. -/
def sampleViewType : TypeExpression :=
  .union [.reference (.identifier "Float32Array") [], .reference (.identifier "Float64Array") []]

/-- The host may supply its domain-specific error handler or request a RangeError. -/
def floatWriterParameters (name : String → String) : List Parameter :=
  let view := TypeExpression.reference (.identifier "Float64Array") []
  let param := fun key ty ↦ Parameter.mk (.identifier (name key)) (some ty)
  let report := TypeExpression.function [] [.mk (.identifier "reason") (some (.keyword .string)),
    .mk (.identifier "operand") (some (.keyword .number))]
    (.keyword .void)
  [param "source" sampleViewType, param "out" view, param "scratch" view,
    param "report" (.union [report, .literal .undefined])]

/-- Parameters of the zero-copy record writer. Capacity is measured in words. -/
def recordWriterParameters (name : String → String) : List Parameter :=
  let arg := fun n ty ↦ Parameter.mk (.identifier (name n)) (some ty)
  let report := TypeExpression.function [] [.mk (.identifier "reason") (some (.keyword .string))]
    (.keyword .void)
  [arg "input" (.reference (.identifier "Uint8Array") []),
    arg "sink" (.reference (.identifier "Uint32Array") []),
    arg "report" (.union [report, .literal .undefined])]

end Translator.TypeScript
