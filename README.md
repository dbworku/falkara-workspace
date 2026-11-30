<p align="center">
  <img alt="Falkara Workspace" src=".github/assets/falkara-workspace.jpg" width="560">
</p>

<h3 align="center">Right by design. Correct by proof.</h3>

<p align="center">Build software from proven pieces, whether you write no code or all of it.</p>

<p align="center">
  <a href="https://discord.gg/U6z6eNRdWb"><img src=".github/assets/badges/discord.svg" alt="Discord: Falkara"></a> <a href="https://x.com/theFalkara"><img src=".github/assets/badges/x.svg" alt="X: @theFalkara"></a>
</p>

---

Falkara Workspace is a platform for building software from pieces of established mathematics. Each piece is defined in Lean on top of Mathlib, follows a published work, and cites it, so nothing is improvised and nothing is a workaround. The code you run is generated from that definition.

Agents write code faster than anyone can review it, and tests catch only what someone thought to test. In Falkara, agents compose software from proven pieces and write the missing ones in Lean. Lean's kernel checks every proof, and a proof never expires: once a piece is in, everything built on it can rely on it.

## Proof and Bridge

The mathematics that a package exposes through Effect, such as the colorimetry of Falkara Presentation and the systems of Falkara Simulation, is stated first in [the theory](theory) in Lean. Lean proves that the mathematics holds, and a bridge checks that the package carries the same mathematics.

### What Lean Proves

Every module of the theory is one of two kinds, and only the second has something to prove:

| Module               | What the theory adds                                                                                                                                                                       | Example                                                                         |
| -------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------- |
| Adopted from Mathlib | The definition of Mathlib itself, so everything built on it can use the lemmas of Mathlib. Mathlib has proved it, and a structure without laws, such as a coalgebra, has nothing to prove. | `Coalgebra`, `Functor`                                                          |
| Built in the theory  | Theorems of its own, one for every claim that a user of the package relies on. Without a theorem, Lean checks its types alone.                                                             | `MealyMachine.series` with `behavior_series`, `Tristimulus.add` with `add_comm` |

### What the Bridge Checks

Lean proves the mathematics in its own model, such as every lawful monad and infinite streams, not in the runtime of Effect. The translator of the theory therefore binds the package to the theory in three ways:

1. Values, such as the white of Falkara Presentation, are computed by Lean and written as they are.
2. Functions, such as `MealyMachine.series` of Falkara Simulation, are written from their definitions in Lean by the rules of the translator, at the identity monad and, as `MealyMachine.seriesEffect`, at the monad of Effect, from the one definition that the theory states for every lawful monad, and so are the instances of the functors, from the equations of their actions that Lean proves. Every rule that assumes a statement of Effect has a vector, a value that the kernel of Lean computes and a test compares, such as the result of a computation that fails, and a round trip prints every body back into Lean and closes it against its definition.
3. Theorems become property tests of the functions, which compare streams on finite prefixes, the theorems in every lawful monad tests at the monad of Effect, and the laws of the functors tests of the instances.

The translator writes the form of the mathematics of a package, its names, types, and comments, and the meaning of a function only by its rules, so a change to the meaning of the mathematics starts in the theory.

The bridge has limits that the theory names. A run takes inputs that never end in the theory, and the laws of its prefixes upon inputs that open with a list are the specification of what it gives upon a stream of Effect that ends, which the rules of the accumulating map and the scan assume. Inputs that fail or need services, a string of TypeScript with a lone surrogate, and a character of more than one code point lie outside the theory.

A design of the editor goes one step further. The kernel of Lean checks the term of every box, and the translator writes the program of the design from the checked terms, with a test that compares the first elements of every stream of the program with those that the kernel computes. The program calls functions of the package that the translator writes from their definitions, such as the behavior of a Mealy machine, so the test checks the chain from the design to the program by the rules of the translator alone, and the property tests of the third way bind those functions to the theory as well.

## License

This repository is licensed under [the MIT License](LICENSE), except the data of the CIE in `theory`, which is licensed under CC BY-SA 4.0, as [the license of the theory](theory/LICENSE) sets out.
