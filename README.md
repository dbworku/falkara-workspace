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

- **One definition, every monad.** A system is written once and runs pure, failing, or with services, from the same definition.
- **Laws, not tests.** What a piece promises is a theorem; tests only bind the generated code to it.
- **Code generated, not written.** The code of every piece is generated from its definition by a translator.
- **Wiring checked by proof.** A system composed in the editor becomes one term, which the proof checker verifies before it runs.
- **Every source cited.** Each definition cites the work it follows, and the build checks that the work exists.

## License

Falkara Workspace is licensed under [the MIT License](LICENSE). Certain components may be subject to additional terms, as set out in the LICENSE file of their directory.
