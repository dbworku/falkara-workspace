// Written by the translator from `Falkara.Simulation.Coalgebra.MealyMachine`, so every change by hand is lost when the translator runs.
import type * as Palette from '#src/Palette';

/** The primitives of the theory that `Falkara.Simulation.Coalgebra.MealyMachine` declares, in the order of their declarations. */
export const primitives: ReadonlyArray<Palette.Primitive> = [
  {
    name: 'MealyMachine.make',
    declaration: 'Falkara.Simulation.MealyMachine',
    title: 'Mealy machine',
    description:
      'A Mealy machine, which gives from every state upon every input an output and the next state in a monad.',
    typeParameters: ['Input', 'Output', 'State'],
    inputs: [],
    outputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    parameters: [
      {
        name: 'structure',
        type: {
          _tag: 'Function',
          parameters: [{ _tag: 'Variable', name: 'State' }],
          result: {
            _tag: 'Function',
            parameters: [{ _tag: 'Variable', name: 'Input' }],
            result: {
              _tag: 'Record',
              name: 'BinaryProductFunctor',
              fields: [
                { name: 'output', type: { _tag: 'Variable', name: 'Output' } },
                { name: 'next', type: { _tag: 'Variable', name: 'State' } },
              ],
            },
          },
        },
      },
    ],
    source: {
      lean: `abbrev MealyMachine (Input Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor m)) (exponentFunctor.obj (Opposite.op Input)))`,
      effect: `export const make = <Input, Output, State>(fields: MealyMachine<Input, Output, State>) => fields;`,
    },
  },
  {
    name: 'MealyMachine.behavior',
    declaration: 'Falkara.Simulation.MealyMachine.behavior',
    title: 'Behavior',
    description:
      'The behavior of a Mealy machine, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another.',
    typeParameters: ['Input', 'Output', 'State'],
    inputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    outputs: [
      { name: 'behavior', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Output' } } },
    ],
    parameters: [
      { name: 'state', type: { _tag: 'Variable', name: 'State' } },
      { name: 'inputs', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Input' } } },
    ],
    source: {
      lean: `def MealyMachine.behavior {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) : Stream' Output :=
  Stream'.mapAccum
    (fun current input ↦
      let step : Input ⟶ Output × machine.V := machine.str current
      let result : Output × machine.V := step input
      (result.1, result.2))
    state inputs`,
      effect: `export interface Behavior {
<Input, Output, State, E = never, R = never>(machine: MealyMachine<Input, Output, State>, state: State, inputs: Stream.Stream<Input, E, R>): Stream.Stream<Output, E, R>;
<Input, Output, State>(machine: MealyMachine<Input, Output, State>, state: State): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
}`,
    },
  },
  {
    name: 'MealyMachine.steps',
    declaration: 'Falkara.Simulation.MealyMachine.steps',
    title: 'Steps',
    description:
      'The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream of the steps that the machine takes upon the inputs one after another, each an output with the next state, the behavior of the machine whose output is the whole step.',
    typeParameters: ['Input', 'Output', 'State'],
    inputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    outputs: [
      {
        name: 'steps',
        type: {
          _tag: 'Stream',
          element: {
            _tag: 'Record',
            name: 'BinaryProductFunctor',
            fields: [
              { name: 'output', type: { _tag: 'Variable', name: 'Output' } },
              { name: 'next', type: { _tag: 'Variable', name: 'State' } },
            ],
          },
        },
      },
    ],
    parameters: [
      { name: 'state', type: { _tag: 'Variable', name: 'State' } },
      { name: 'inputs', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Input' } } },
    ],
    source: {
      lean: `def MealyMachine.steps {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    Stream' ((binaryProductFunctor.obj Output).obj machine.V) :=
  Stream'.mapAccum
    (fun current input ↦
      let step : Input ⟶ Output × machine.V := machine.str current
      let result : Output × machine.V := step input
      (result, result.2))
    state inputs`,
      effect: `export interface Steps {
<Input, Output, State, E = never, R = never>(machine: MealyMachine<Input, Output, State>, state: State, inputs: Stream.Stream<Input, E, R>): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
<Input, Output, State>(machine: MealyMachine<Input, Output, State>, state: State): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
}`,
    },
  },
  {
    name: 'MealyMachine.mapOutput',
    declaration: 'Falkara.Simulation.MealyMachine.mapOutput',
    title: 'Map output',
    description:
      'The machine that maps every output of a Mealy machine by a function, upon the state space of the machine.',
    typeParameters: ['Input', 'Output', 'MappedOutput', 'State'],
    inputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    outputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'MappedOutput' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    parameters: [
      {
        name: 'f',
        type: {
          _tag: 'Function',
          parameters: [{ _tag: 'Variable', name: 'Output' }],
          result: { _tag: 'Variable', name: 'MappedOutput' },
        },
      },
    ],
    source: {
      lean: `def MealyMachine.mapOutput {Input Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (f : (output : Output) → MappedOutput) :
    MealyMachine Input MappedOutput m where
  V := machine.V
  str := TypeCat.ofHom fun state ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦
      (fun (result : Output × machine.V) ↦ (f result.1, result.2)) <$> step input :
      Input ⟶ m (MappedOutput × machine.V))`,
      effect: `export interface MapOutput {
<Input, Output, MappedOutput, State>(machine: MealyMachine<Input, Output, State>, f: (output: Output) => MappedOutput): MealyMachine<Input, MappedOutput, State>;
<Output, MappedOutput>(f: (output: Output) => MappedOutput): <Input, State>(machine: MealyMachine<Input, Output, State>) => MealyMachine<Input, MappedOutput, State>;
}`,
    },
  },
  {
    name: 'MealyMachine.mapInput',
    declaration: 'Falkara.Simulation.MealyMachine.mapInput',
    title: 'Map input',
    description:
      'The machine that maps every input by a function before a Mealy machine takes it, upon the state space of the machine.',
    typeParameters: ['Input', 'MappedInput', 'Output', 'State'],
    inputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    outputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'MappedInput' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'State' },
          ],
        },
      },
    ],
    parameters: [
      {
        name: 'f',
        type: {
          _tag: 'Function',
          parameters: [{ _tag: 'Variable', name: 'MappedInput' }],
          result: { _tag: 'Variable', name: 'Input' },
        },
      },
    ],
    source: {
      lean: `def MealyMachine.mapInput {Input MappedInput Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (f : (input : MappedInput) → Input) :
    MealyMachine MappedInput Output m where
  V := machine.V
  str := TypeCat.ofHom fun state ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦ step (f input) : MappedInput ⟶ m (Output × machine.V))`,
      effect: `export interface MapInput {
<Input, MappedInput, Output, State>(machine: MealyMachine<Input, Output, State>, f: (input: MappedInput) => Input): MealyMachine<MappedInput, Output, State>;
<Input, MappedInput>(f: (input: MappedInput) => Input): <Output, State>(machine: MealyMachine<Input, Output, State>) => MealyMachine<MappedInput, Output, State>;
}`,
    },
  },
  {
    name: 'MealyMachine.series',
    declaration: 'Falkara.Simulation.MealyMachine.series',
    title: 'Series',
    description:
      'The machine that feeds every output of a Mealy machine into another as its input, upon the pairs of the states of the two machines.',
    typeParameters: ['Input', 'Middle', 'Output', 'FirstState', 'SecondState'],
    inputs: [
      {
        name: 'first',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Middle' },
            { _tag: 'Variable', name: 'FirstState' },
          ],
        },
      },
      {
        name: 'second',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Middle' },
            { _tag: 'Variable', name: 'Output' },
            { _tag: 'Variable', name: 'SecondState' },
          ],
        },
      },
    ],
    outputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'Input' },
            { _tag: 'Variable', name: 'Output' },
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'FirstState' },
              second: { _tag: 'Variable', name: 'SecondState' },
            },
          ],
        },
      },
    ],
    parameters: [],
    source: {
      lean: `def MealyMachine.series {Input Middle Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (first : MealyMachine Input Middle m) (second : MealyMachine Middle Output m) :
    MealyMachine Input Output m where
  V := first.V × second.V
  str := TypeCat.ofHom fun (firstState, secondState) ↦
    let firstStep : Input ⟶ m (Middle × first.V) := first.str firstState
    let secondStep : Middle ⟶ m (Output × second.V) := second.str secondState
    (TypeCat.ofHom fun input ↦
      firstStep input >>= fun (firstResult : Middle × first.V) ↦
        (fun (secondResult : Output × second.V) ↦
          (secondResult.1, firstResult.2, secondResult.2)) <$> secondStep firstResult.1 :
      Input ⟶ m (Output × first.V × second.V))`,
      effect: `export interface Series {
<Input, Middle, Output, FirstState, SecondState>(first: MealyMachine<Input, Middle, FirstState>, second: MealyMachine<Middle, Output, SecondState>): MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
<Middle, Output, SecondState>(second: MealyMachine<Middle, Output, SecondState>): <Input, FirstState>(first: MealyMachine<Input, Middle, FirstState>) => MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
}`,
    },
  },
  {
    name: 'MealyMachine.parallel',
    declaration: 'Falkara.Simulation.MealyMachine.parallel',
    title: 'Parallel',
    description:
      'The machine that runs two Mealy machines side by side, each upon its part of every input, upon the pairs of the states of the two machines.',
    typeParameters: [
      'FirstInput',
      'FirstOutput',
      'SecondInput',
      'SecondOutput',
      'FirstState',
      'SecondState',
    ],
    inputs: [
      {
        name: 'first',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'FirstInput' },
            { _tag: 'Variable', name: 'FirstOutput' },
            { _tag: 'Variable', name: 'FirstState' },
          ],
        },
      },
      {
        name: 'second',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            { _tag: 'Variable', name: 'SecondInput' },
            { _tag: 'Variable', name: 'SecondOutput' },
            { _tag: 'Variable', name: 'SecondState' },
          ],
        },
      },
    ],
    outputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'FirstInput' },
              second: { _tag: 'Variable', name: 'SecondInput' },
            },
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'FirstOutput' },
              second: { _tag: 'Variable', name: 'SecondOutput' },
            },
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'FirstState' },
              second: { _tag: 'Variable', name: 'SecondState' },
            },
          ],
        },
      },
    ],
    parameters: [],
    source: {
      lean: `def MealyMachine.parallel {FirstInput FirstOutput SecondInput SecondOutput : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (first : MealyMachine FirstInput FirstOutput m)
    (second : MealyMachine SecondInput SecondOutput m) :
    MealyMachine (FirstInput × SecondInput) (FirstOutput × SecondOutput) m where
  V := first.V × second.V
  str := TypeCat.ofHom fun (firstState, secondState) ↦
    let firstStep : FirstInput ⟶ m (FirstOutput × first.V) := first.str firstState
    let secondStep : SecondInput ⟶ m (SecondOutput × second.V) := second.str secondState
    (TypeCat.ofHom fun (firstInput, secondInput) ↦
      Applicative.map₂
        (fun (firstResult : FirstOutput × first.V) (secondResult : SecondOutput × second.V) ↦
          ((firstResult.1, secondResult.1), firstResult.2, secondResult.2))
        (firstStep firstInput) (secondStep secondInput) :
      FirstInput × SecondInput ⟶ m ((FirstOutput × SecondOutput) × first.V × second.V))`,
      effect: `export interface Parallel {
<FirstInput, FirstOutput, SecondInput, SecondOutput, FirstState, SecondState>(first: MealyMachine<FirstInput, FirstOutput, FirstState>, second: MealyMachine<SecondInput, SecondOutput, SecondState>): MealyMachine<readonly [FirstInput, SecondInput], readonly [FirstOutput, SecondOutput], readonly [FirstState, SecondState]>;
<SecondInput, SecondOutput, SecondState>(second: MealyMachine<SecondInput, SecondOutput, SecondState>): <FirstInput, FirstOutput, FirstState>(first: MealyMachine<FirstInput, FirstOutput, FirstState>) => MealyMachine<readonly [FirstInput, SecondInput], readonly [FirstOutput, SecondOutput], readonly [FirstState, SecondState]>;
}`,
    },
  },
];
