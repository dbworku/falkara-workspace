module

public import Citation.Citation

meta import Citation.Citation
meta import Lean.CoreM
meta import Lean.ToExpr

/-!
# Citation

The module defines the checks of the address of an item of a work: the page of the item where the
work has a page for every item, even where it has a DOI as well, the DOI of the work followed by the
label of the item where it has a DOI alone, and none where the work has neither. The checks cite
works of their own, so they hold for the works of every project, and take the DOI prefix 10.5555,
which Crossref reserves for examples.
-/

public section

/-- The vocabulary that the checks cite, a work with a page for every entry and a DOI. -/
def Checks.vocabulary : Citation.Work where
  author := "Falkara"
  title := "The Vocabulary of the Checks"
  year := 2026
  doi := some "10.5555/vocabulary"
  itemAddress := some "https://example.com/term/"

/-- The table that the checks cite, a work with a DOI. -/
def Checks.table : Citation.Work where
  author := "Falkara"
  title := "The Table of the Checks"
  year := 2026
  doi := some "10.5555/table"

/-- The notes that the checks cite, a work with neither a page for every item nor a DOI. -/
def Checks.notes : Citation.Work where
  author := "Falkara"
  title := "The Notes of the Checks"
  year := 2026

/-- info: [some "https://example.com/term/17-23-053", some "https://doi.org/10.5555/table Column 1", none] -/
#guard_msgs in
#eval show Lean.CoreM (List (Option String)) from do
  let environment ← Lean.getEnv
  return [Citation.addressOf? environment { label := "17-23-053", work := ``Checks.vocabulary },
    Citation.addressOf? environment { label := "Column 1", work := ``Checks.table },
    Citation.addressOf? environment { label := "Section 1", work := ``Checks.notes }]
