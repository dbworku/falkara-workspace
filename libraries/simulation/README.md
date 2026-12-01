# Falkara Simulation

Falkara Simulation is an [Effect-based](https://effect.website/) TypeScript library for simulating state-based systems from streams to machines driven by input. Each system has a structure that takes a state one step further, and the library runs the system as a `Stream` of Effect.

Every system has the same form: a state space and a [structure](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra) that gives what follows from every state. Systems of the [Game of Life](https://doi.org/10.1038/scientificamerican1070-120) whose boards live forever, die out, or change by the moves of a player differ only in what their structures give. The rule of the game is written once, as a plain function from a board to its next generation, and each kind of system takes that one rule: as a stream of generations, as a game that ends once the board dies out, or as a machine that reads the moves of a player. We named that form once after the theory of [coalgebras](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra) and built every kind of system and every [behavior](https://doi.org/10.1017/CBO9781316823187) on that form rather than as a special case.

Types and behaviors follow a theory checked in [Lean](https://lean-lang.org/), so they say exactly what the theory says.

## Spotlight

The [Game of Life](https://doi.org/10.1038/scientificamerican1070-120) runs as a [stream coalgebra](https://doi.org/10.1017/CBO9781316823187). A board of living cells goes in, and a stream of every following generation comes out one at a time for as long as the stream is read.

```ts
import { StreamCoalgebra } from '@falkara/simulation';
import { Array, Effect, HashMap, HashSet, Option, Stream } from 'effect';

// A board holds its living cells, each written as `column,row`.
type Board = HashSet.HashSet<string>;

// The offsets in column and row from a cell to its eight neighbors.
const neighborOffsets = [
  [-1, -1],
  [0, -1],
  [1, -1],
  [-1, 0],
  [1, 0],
  [-1, 1],
  [0, 1],
  [1, 1],
] as const;

// Gives the next generation of a board, in which a cell survives with two or three living neighbors and is born with three.
const generation = (board: Board): Board => {
  const neighborCounts = HashSet.reduce(board, HashMap.empty<string, number>(), (counts, cell) => {
    const [column = 0, row = 0] = cell.split(',').map(Number);
    return Array.reduce(neighborOffsets, counts, (current, [columnOffset, rowOffset]) =>
      HashMap.modifyAt(current, `${column + columnOffset},${row + rowOffset}`, (count) =>
        Option.some(Option.getOrElse(count, () => 0) + 1),
      ),
    );
  });
  return HashSet.fromIterable(
    HashMap.keys(
      HashMap.filter(
        neighborCounts,
        (count, cell) => count === 3 || (count === 2 && HashSet.has(board, cell)),
      ),
    ),
  );
};

// The stream coalgebra of the Game of Life, which gives from every board the board and its next generation.
const system = StreamCoalgebra.make({
  structure: (board: Board) => ({ output: board, next: generation(board) }),
});

const blinker = HashSet.make('0,1', '1,1', '2,1');

await StreamCoalgebra.behavior(system, blinker).pipe(
  Stream.take(3),
  Stream.runCollect,
  Effect.runPromise,
);
// [
//   HashSet('0,1', '1,1', '2,1'),   a row of three
//   HashSet('1,0', '1,1', '1,2'),   a column of three
//   HashSet('0,1', '1,1', '2,1'),   a row again
// ]
```

The stream never ends, so the code that reads the stream decides how far to go, here three generations. The structure gives the output and the next state by name, as `output` and `next`, and `make` takes the types of the system from the annotations of the parameters of its structure, such as `(board: Board)`, or else from its type arguments. The package gives every module at its root as a namespace, as `import { StreamCoalgebra } from '@falkara/simulation'`, and as a path of its own, as `@falkara/simulation/Coalgebra/StreamCoalgebra`.

Every example on this page runs as a test in [`examples`](examples), one file for each module, beside more examples, such as a glider that moves across the board, and every block of code on the page type-checks as a module of its own in [`examples/README`](examples/README), which a test keeps the same as the page. The rule of the Game of Life lives there in [`GameOfLife.ts`](examples/GameOfLife.ts).

## Behavior

Every kind of system says what its [structure](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra) gives, and each comes with its [behavior](https://doi.org/10.1017/CBO9781316823187) (Jacobs, Definition 2.3.1), which applies the structure from state to state and returns a `Stream` of Effect. A system is a value of Effect that a constructor of its kind builds, such as `make`, never an object written in place, so TypeScript refuses `{ structure }` where it expects a system, and every system pipes, as `system.pipe(f)` gives `f(system)`.

- A **[stream coalgebra](https://doi.org/10.1017/CBO9781316823187)** (Jacobs, Corollary 2.3.6.1) gives from every state an output and the next state. Its behavior never ends. The Game of Life above is one.
- A **[sequence coalgebra](https://doi.org/10.1017/CBO9781316823187)** (Jacobs, Section 2.2.1) gives from every state either nothing or an output and the next state. Its behavior ends where the coalgebra gives nothing. A board that dies out ends its game:

  ```ts
  import { SequenceCoalgebra } from '@falkara/simulation';

  const system = SequenceCoalgebra.make({
    structure: (board: Board) =>
      HashSet.isEmpty(board)
        ? Option.none()
        : Option.some({ output: board, next: generation(board) }),
  });

  await SequenceCoalgebra.behavior(system, HashSet.make('0,0', '1,0')).pipe(
    Stream.runCollect,
    Effect.runPromise,
  );
  // [HashSet('0,0', '1,0')]: the board of two cells, and then the end, as both cells die.
  ```

- A **[Mealy machine](https://doi.org/10.1017/CBO9781316823187)** (Jacobs, Exercise 2.3.2) waits in every state for an input and then gives an output and the next state, so its output depends on the input as well. A player who brings one cell to life before every generation sees how many cells live after the generation:

  ```ts
  import { MealyMachine } from '@falkara/simulation';

  const system = MealyMachine.make({
    structure: (board: Board) => (cell: string) => {
      const next = generation(HashSet.add(board, cell));
      return { output: HashSet.size(next), next };
    },
  });

  await Stream.make('1,1', '5,5').pipe(
    MealyMachine.behavior(system, HashSet.make('0,1', '2,1')),
    Stream.runCollect,
    Effect.runPromise,
  );
  // [3, 3]: 3 after the row of three cells turns into a column and 3 after the lone cell at `5,5` dies.
  ```

- A **[deterministic automaton](https://doi.org/10.1017/CBO9781316823187)** (Jacobs, Section 2.2.3) gives from every state an output and the next state upon every input, so its output depends on the state alone. A deterministic automaton is also called a Moore machine. An automaton that counts the living cells of the board before every move first gives the count of the board as it was. Upon every move it brings the cell of the player to life and moves on to the next generation:

  ```ts
  import { DeterministicAutomaton } from '@falkara/simulation';

  const system = DeterministicAutomaton.make({
    structure: (board: Board) => ({
      output: HashSet.size(board),
      next: (cell: string) => generation(HashSet.add(board, cell)),
    }),
  });

  await Stream.make('1,1').pipe(
    DeterministicAutomaton.behavior(system, HashSet.make('0,1', '2,1')),
    Stream.runCollect,
    Effect.runPromise,
  );
  // [2, 3]: 2 before the move and 3 after it.
  ```

- A **resumption coalgebra** gives from every state either a result or an output and the next state. It generalizes a sequence coalgebra (Jacobs, Section 2.2.1), which gives nothing where it ends. Jacobs gives it no name, so the library names it after the coinductive [resumptions](https://doi.org/10.1016/j.entcs.2014.10.015) of Piróg and Gibbons. Its behavior ends where it gives a result, and its `channel` is a `Channel` of Effect that emits the outputs and ends with the result. A game ends with the reason it ends for:

  ```ts
  import { ResumptionCoalgebra } from '@falkara/simulation';
  import { Channel, Result } from 'effect';

  const system = ResumptionCoalgebra.make({
    structure: (board: Board) =>
      HashSet.isEmpty(board)
        ? Result.fail('Extinct' as const)
        : HashSet.size(board) > 100
          ? Result.fail('Overcrowded' as const)
          : Result.succeed({ output: board, next: generation(board) }),
  });

  await ResumptionCoalgebra.channel(system, HashSet.make('0,0', '1,0')).pipe(
    Channel.runDrain,
    Effect.runPromise,
  );
  // 'Extinct': the board of two cells dies out after one generation.
  ```

A Mealy machine and a deterministic automaton read their inputs from any `Stream` of Effect and carry its errors and requirements on to their outputs, so inputs may come from a socket, a timer, or a user. The stream of inputs pipes into the behavior, as above, or comes as its last argument, as `MealyMachine.behavior(system, board, moves)`.

## Effects

Every kind of system also takes steps that are effects of Effect, which may fail, need services, or draw random numbers. Its `makeEffect` makes such a system, and its functions that run the steps have twins named with `Effect`, such as `behaviorEffect` beside `behavior`, which carry the failures and the requirements of the steps on to the stream. A board that a random cell joins before every generation grows the same way for the same seed:

```ts
import { Random } from 'effect';

const system = StreamCoalgebra.makeEffect({
  structure: (board: Board) =>
    Effect.map(Random.nextIntBetween(0, 2), (column) => ({
      output: HashSet.size(board),
      next: generation(HashSet.add(board, `${column},0`)),
    })),
});

await StreamCoalgebra.behaviorEffect(system, blinker).pipe(
  Stream.take(3),
  Stream.runCollect,
  Random.withSeed('glider'),
  Effect.runPromise,
);
// [3, 7, 6]: the sizes of the first three boards, the same on every run with the seed.
```

A system whose steps are effects is a system of the same kind in the monad `EffectFunctor`, as `StreamCoalgebra.StreamCoalgebra<number, Board, EffectFunctor.EffectFunctor<never, never>>`, and the systems without effects are those in the identity monad `Functor.Id`, which every kind takes unless told otherwise.

## Steps and composition

A system takes one step whenever its `structure` is called, and `steps` gives every step of a run with the state that it leads to, so a run goes on from any of them as a new run from that state. Mealy machines compose into Mealy machines: `series` feeds every output of a machine into another, `parallel` runs two side by side, and `mapInput` and `mapOutput` change what a machine reads and gives, while `toMealyMachine` brings a stream coalgebra or a deterministic automaton among them. Every one of them also takes its machine last, so a machine pipes into it:

```ts
const player = MealyMachine.make({
  structure: (board: Board) => (cell: string) => {
    const next = generation(HashSet.add(board, cell));
    return { output: HashSet.size(next), next };
  },
});

const peak = MealyMachine.make({
  structure: (highest: number) => (count: number) => ({
    output: Math.max(highest, count),
    next: Math.max(highest, count),
  }),
});

const record = player.pipe(
  MealyMachine.series(peak),
  MealyMachine.mapOutput((highest) => `at most ${highest} cells`),
);

await Stream.make('1,1', '5,5').pipe(
  MealyMachine.steps(record, [HashSet.make('0,1', '2,1'), 0]),
  Stream.runCollect,
  Effect.runPromise,
);
// [
//   { output: 'at most 3 cells', next: [HashSet('1,0', '1,1', '1,2'), 3] },
//   { output: 'at most 3 cells', next: [HashSet('0,1', '1,1', '2,1'), 3] },
// ]
```

A composed machine keeps the states of its machines as a pair, and the machines whose steps are effects compose by the twins `seriesEffect` and `parallelEffect`, which run the effect of the first machine before the effect of the second. The combinators are the operations of the category of circuits of [Katis, Sabadini, and Walters](https://doi.org/10.1051/ita:2002009): `series` composes, `identity` is its unit, `ofFunction` lifts a function, `parallel` takes products, and `feedback` closes a loop through a delay, while `mapOutput(f)` is `series` with `ofFunction(f)` after the machine and `mapInput(f)` the same before it. Their laws are theorems of the theory, at the identity monad and in every lawful monad, which the tests of the package check, and the library declares no classes of them, such as `Category`, `Profunctor`, or `Arrow` of Haskell, as Mathlib has none to instantiate.

## Coalgebra

A kind of system that the library does not name is a coalgebra all the same. A [coalgebra](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra) is a state space together with a coalgebra structure `structure` that takes every state to a value of an [endofunctor](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor), such as an `Option` of the next state or a product of an output and the next state. `Coalgebra.make` takes the `Functor` instance of the endofunctor, from which TypeScript infers the endofunctor, and then the coalgebra structure, whose parameter gives the state. A system that takes a board to its next generation until the board dies out is a coalgebra of `Option` that gives no output:

```ts
import { Coalgebra, Functor } from '@falkara/simulation';

const option = Functor.make<Option.OptionTypeLambda>({ map: Option.map });

const system = Coalgebra.make(option)({
  structure: (board: Board) =>
    HashSet.isEmpty(board) ? Option.none() : Option.some(generation(board)),
});

system.structure(blinker);
// Option.some(HashSet('1,0', '1,1', '1,2')), the column of three that follows the row.
```

An endofunctor is a type lambda of Effect whose object is its `Target`, and the library fixes every other slot of the lambda at `never`, as an endofunctor maps a single type. A type lambda of Effect that keeps a further type in another slot, such as `Result.ResultTypeLambda`, which keeps the failure in `Out1`, therefore gives a coalgebra that never fails. An endofunctor with a failure takes the failure as a type parameter of its own type lambda instead, as `BinaryCoproductFunctor` takes its summand. A board that fails once it grows too crowded is a coalgebra of that endofunctor:

```ts
import { BinaryCoproductFunctor } from '@falkara/simulation';

const system = Coalgebra.make(BinaryCoproductFunctor.functor<'Overcrowded'>())({
  structure: (board: Board) =>
    HashSet.size(board) > 100 ? Result.fail('Overcrowded') : Result.succeed(generation(board)),
});

system.structure(blinker);
// Result.succeed(HashSet('1,0', '1,1', '1,2')), as three cells are far from a crowd.
```

Every kind above is a coalgebra of an endofunctor that the module `Functor` and its folder build: a product of an output and the next state (`BinaryProductFunctor`, whose values are `Product`s with the fields `output` and `next`), a result or a value (`BinaryCoproductFunctor`), a function of an input (`ExponentFunctor`), an effect (`EffectFunctor`), a constant (`Functor.Const`), the identity (`Functor.Id`), and two endofunctors one after the other (`Functor.Comp`). Each endofunctor comes with its [`Functor`](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor) instance, such as `BinaryProductFunctor.functor` and `Functor.comp`, and `Functor.axioms` gives the [axioms](https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor) of every instance as predicates to test an instance of a new endofunctor, as [`Functor.test.ts`](examples/Functor.test.ts) does for steps that count the cells they bring to life. The `map` of an instance changes what a value of the endofunctor holds and keeps the form of the value, so a product stays a product.

Every system of every kind is a value of the same type of Effect: `Coalgebra.of` builds it from its fields, as every constructor and every combinator does, which gives it `pipe` and the brand of the package, and `Coalgebra.isCoalgebra` tells by the brand whether a value is a system, as `Schedule.isSchedule` tells a schedule.

## Theory

The library is written from a theory in Lean. Each type, each constructor, and each function, such as a [behavior](https://doi.org/10.1017/CBO9781316823187), is generated from a definition of the theory, which states it once for every lawful monad, so that the function whose steps are values and its twin whose steps are effects, such as `behavior` and `behaviorEffect`, come from the same definition. The instance of every endofunctor is generated from the action of the endofunctor that the theory proves, and the channel of a resumption coalgebra from the map into the final coalgebra of its functor, the resumptions. Every file of `src` is written by the translator, its tests from the theorems, and `examples/` holds the uses of the library and the tests of its types.

The definitions build on the Lean library [Mathlib](https://leanprover-community.github.io/mathlib4_docs/) and take the names that Jacobs gives them in [Introduction to Coalgebra](https://doi.org/10.1017/CBO9781316823187) (2017): coalgebra, stream coalgebra, sequence coalgebra, Mealy machine, deterministic automaton, and behavior, and the resumption coalgebra takes its name from [The Coinductive Resumption Monad](https://doi.org/10.1016/j.entcs.2014.10.015) of Piróg and Gibbons (2014). The theory proves what every composition does to a behavior, such as that two machines in series behave as the second machine upon the behavior of the first. Each comment in the code cites the definition that its terms come from.

## License

Falkara Simulation is licensed under [MIT](LICENSE).
