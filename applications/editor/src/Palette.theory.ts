// Written by the palette program from `Falkara.Simulation.Coalgebra.MealyMachine`, so every change by hand is lost when the palette program runs.
import { Function, Option, Rational } from 'effect';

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
    leaf: false,
    delay: false,
    signals: {
      inputs: [{ name: 'input', type: { _tag: 'Variable', name: 'Input' } }],
      outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Output' } }],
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
        { name: 'state', type: { _tag: 'Variable', name: 'State' } },
      ],
    },
    source: {
      lean: `abbrev MealyMachine (Input Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor m)) (exponentFunctor.obj (Opposite.op Input)))`,
      effect: `export const make = <Input, Output, State>(fields: {
/** The function that gives the next step of the system from a state. */
readonly structure: (state: State) => (input: Input) => HKT.Kind<Functor.Id, never, never, never, { readonly output: Output; readonly next: State }>;
}): MealyMachine<Input, Output, State> => of(fields);`,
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
    leaf: false,
    delay: false,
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
    leaf: false,
    delay: false,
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
    leaf: false,
    delay: false,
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
    leaf: false,
    delay: false,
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
    leaf: false,
    delay: false,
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
    leaf: false,
    delay: false,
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
  {
    name: 'MealyMachine.ofFunction',
    declaration: 'Falkara.Simulation.MealyMachine.ofFunction',
    title: 'Of function',
    description:
      'The machine that gives upon every input the value of a function at the input, upon a state that holds nothing.',
    typeParameters: ['Input', 'Output'],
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
            { _tag: 'Unit' },
          ],
        },
      },
    ],
    parameters: [
      {
        name: 'f',
        type: {
          _tag: 'Function',
          parameters: [{ _tag: 'Variable', name: 'Input' }],
          result: { _tag: 'Variable', name: 'Output' },
        },
      },
    ],
    leaf: false,
    delay: false,
    signals: {
      inputs: [{ name: 'input', type: { _tag: 'Variable', name: 'Input' } }],
      outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Output' } }],
      parameters: [
        {
          name: 'f',
          type: {
            _tag: 'Function',
            parameters: [{ _tag: 'Variable', name: 'Input' }],
            result: { _tag: 'Variable', name: 'Output' },
          },
        },
      ],
    },
    source: {
      lean: `def MealyMachine.ofFunction {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (f : (input : Input) → Output) : MealyMachine Input Output m where
  V := PUnit
  str := TypeCat.ofHom fun state ↦
    (TypeCat.ofHom fun input ↦ pure (f input, state) : Input ⟶ m (Output × PUnit))`,
      effect: `export type OfFunction = <Input, Output>(f: (input: Input) => Output) => MealyMachine<Input, Output, void>;`,
    },
  },
  {
    name: 'MealyMachine.feedback',
    declaration: 'Falkara.Simulation.MealyMachine.feedback',
    title: 'Feedback',
    description:
      'The machine that feeds the second part of every output of a Mealy machine back as the second part of its next input, upon the pairs of a state of the machine and the value fed back, so the first value fed back is a part of the state that it starts from.',
    typeParameters: ['Input', 'Output', 'Loop', 'State'],
    inputs: [
      {
        name: 'machine',
        type: {
          _tag: 'Named',
          name: 'MealyMachine',
          arguments: [
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'Input' },
              second: { _tag: 'Variable', name: 'Loop' },
            },
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'Output' },
              second: { _tag: 'Variable', name: 'Loop' },
            },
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
            { _tag: 'Variable', name: 'Output' },
            {
              _tag: 'Product',
              first: { _tag: 'Variable', name: 'State' },
              second: { _tag: 'Variable', name: 'Loop' },
            },
          ],
        },
      },
    ],
    parameters: [],
    leaf: false,
    delay: false,
    source: {
      lean: `def MealyMachine.feedback {Input Output Loop : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine (Input × Loop) (Output × Loop) m) :
    MealyMachine Input Output m where
  V := machine.V × Loop
  str := TypeCat.ofHom fun (state, loop) ↦
    let step : Input × Loop ⟶ m ((Output × Loop) × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦
      (fun (result : (Output × Loop) × machine.V) ↦ (result.1.1, result.2, result.1.2)) <$>
        step (input, loop) :
      Input ⟶ m (Output × machine.V × Loop))`,
      effect: `export type Feedback = <Input, Output, Loop, State>(machine: MealyMachine<readonly [Input, Loop], readonly [Output, Loop], State>) => MealyMachine<Input, Output, readonly [State, Loop]>;`,
    },
  },
];

/** The plumbing of a diagram of signals, each with the ports and the parameters that the compiler of the checker gives its kind. */
export const plumbing: ReadonlyArray<Palette.Primitive> = [
  {
    name: 'Wiring.input',
    declaration: '',
    title: 'Input',
    description: 'An input of the diagram, the signal of a stream of values.',
    typeParameters: ['Value'],
    inputs: [],
    outputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }],
    parameters: [
      { name: 'inputs', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Value' } } },
    ],
    leaf: false,
    delay: false,
    source: { lean: ``, effect: `` },
  },
  {
    name: 'Wiring.constant',
    declaration: '',
    title: 'Constant',
    description: 'A constant, which gives one value at every step.',
    typeParameters: ['Value'],
    inputs: [],
    outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Value' } }],
    parameters: [{ name: 'value', type: { _tag: 'Variable', name: 'Value' } }],
    leaf: false,
    delay: false,
    source: { lean: ``, effect: `` },
  },
  {
    name: 'Wiring.output',
    declaration: '',
    title: 'Output',
    description: 'An output of the diagram, the signal that it gives.',
    typeParameters: ['Value'],
    inputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }],
    outputs: [],
    parameters: [],
    leaf: false,
    delay: false,
    source: { lean: ``, effect: `` },
  },
  {
    name: 'Wiring.delay',
    declaration: '',
    title: 'Delay',
    description:
      'A delay, which gives at every step the value that its input took at the step before.',
    typeParameters: ['Value'],
    inputs: [{ name: 'input', type: { _tag: 'Variable', name: 'Value' } }],
    outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Value' } }],
    parameters: [{ name: 'initial', type: { _tag: 'Variable', name: 'Value' } }],
    leaf: false,
    delay: true,
    source: { lean: ``, effect: `` },
  },
  {
    name: 'Wiring.pair',
    declaration: 'Prod.mk',
    title: 'Pair',
    description: 'The pair of two signals, their product.',
    typeParameters: ['First', 'Second'],
    inputs: [
      { name: 'first', type: { _tag: 'Variable', name: 'First' } },
      { name: 'second', type: { _tag: 'Variable', name: 'Second' } },
    ],
    outputs: [
      {
        name: 'pair',
        type: {
          _tag: 'Product',
          first: { _tag: 'Variable', name: 'First' },
          second: { _tag: 'Variable', name: 'Second' },
        },
      },
    ],
    parameters: [],
    leaf: false,
    delay: false,
    source: { lean: `(first, second)`, effect: `[first, second] as const` },
  },
  {
    name: 'Wiring.first',
    declaration: 'Prod.fst',
    title: 'First',
    description: 'The first component of a signal that is a pair, its first projection.',
    typeParameters: ['First', 'Second'],
    inputs: [
      {
        name: 'pair',
        type: {
          _tag: 'Product',
          first: { _tag: 'Variable', name: 'First' },
          second: { _tag: 'Variable', name: 'Second' },
        },
      },
    ],
    outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'First' } }],
    parameters: [],
    leaf: false,
    delay: false,
    source: { lean: `pair.1`, effect: `pair[0]` },
  },
  {
    name: 'Wiring.second',
    declaration: 'Prod.snd',
    title: 'Second',
    description: 'The second component of a signal that is a pair, its second projection.',
    typeParameters: ['First', 'Second'],
    inputs: [
      {
        name: 'pair',
        type: {
          _tag: 'Product',
          first: { _tag: 'Variable', name: 'First' },
          second: { _tag: 'Variable', name: 'Second' },
        },
      },
    ],
    outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'Second' } }],
    parameters: [],
    leaf: false,
    delay: false,
    source: { lean: `pair.2`, effect: `pair[1]` },
  },
];

/** The operations upon signals, each its primitive with the structure of Mathlib that it belongs to and the function that computes it, as the target Effect writes it. */
export const operations: ReadonlyArray<Palette.Operation> = [
  {
    primitive: {
      name: 'Operation.add',
      declaration: 'Workspace.Box.Field.add',
      title: 'Add',
      description: 'The sum of two rational numbers, the addition of their field.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first + second`, effect: `Rational.sum(first, second)` },
    },
    category: 'field',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Rational.sum(first, second),
  },
  {
    primitive: {
      name: 'Operation.subtract',
      declaration: 'Workspace.Box.Field.subtract',
      title: 'Subtract',
      description: 'The difference of two rational numbers, the subtraction of their field.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first - second`, effect: `Rational.subtract(first, second)` },
    },
    category: 'field',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Rational.subtract(first, second),
  },
  {
    primitive: {
      name: 'Operation.multiply',
      declaration: 'Workspace.Box.Field.multiply',
      title: 'Multiply',
      description: 'The product of two rational numbers, the multiplication of their field.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first * second`, effect: `Rational.multiply(first, second)` },
    },
    category: 'field',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Rational.multiply(first, second),
  },
  {
    primitive: {
      name: 'Operation.divide',
      declaration: 'Workspace.Box.Field.divide',
      title: 'Divide',
      description:
        'The quotient of two rational numbers, the division of their field, which is 0 where the divisor is 0.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: {
        lean: `first / second`,
        effect: `Option.getOrElse(Rational.divide(first, second), Function.constant(Rational.fromBigInt(0n)))`,
      },
    },
    category: 'field',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Option.getOrElse(Rational.divide(first, second), Function.constant(Rational.fromBigInt(0n))),
  },
  {
    primitive: {
      name: 'Operation.minimum',
      declaration: 'Workspace.Box.LinearOrder.minimum',
      title: 'Minimum',
      description: 'The lesser of two rational numbers, the minimum of their order.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first ⊓ second`, effect: `Rational.min(first, second)` },
    },
    category: 'order',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Rational.min(first, second),
  },
  {
    primitive: {
      name: 'Operation.maximum',
      declaration: 'Workspace.Box.LinearOrder.maximum',
      title: 'Maximum',
      description: 'The greater of two rational numbers, the maximum of their order.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first ⊔ second`, effect: `Rational.max(first, second)` },
    },
    category: 'order',
    operate: (first: Rational.Rational, second: Rational.Rational): Rational.Rational =>
      Rational.max(first, second),
  },
  {
    primitive: {
      name: 'Operation.lessThan',
      declaration: 'Workspace.Box.LinearOrder.lessThan',
      title: 'Less than',
      description: 'Whether the first rational number is less than the second.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `decide (first < second)`, effect: `Rational.isLessThan(first, second)` },
    },
    category: 'order',
    operate: (first: Rational.Rational, second: Rational.Rational): boolean =>
      Rational.isLessThan(first, second),
  },
  {
    primitive: {
      name: 'Operation.atMost',
      declaration: 'Workspace.Box.LinearOrder.atMost',
      title: 'At most',
      description: 'Whether the first rational number is at most the second.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: {
        lean: `decide (first ≤ second)`,
        effect: `Rational.isLessThanOrEqualTo(first, second)`,
      },
    },
    category: 'order',
    operate: (first: Rational.Rational, second: Rational.Rational): boolean =>
      Rational.isLessThanOrEqualTo(first, second),
  },
  {
    primitive: {
      name: 'Operation.equal',
      declaration: 'Workspace.Box.LinearOrder.equal',
      title: 'Equal',
      description: 'Whether two rational numbers are equal.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Rational' } },
        { name: 'second', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `decide (first = second)`, effect: `Rational.equals(first, second)` },
    },
    category: 'order',
    operate: (first: Rational.Rational, second: Rational.Rational): boolean =>
      Rational.equals(first, second),
  },
  {
    primitive: {
      name: 'Operation.and',
      declaration: 'Workspace.Box.BooleanAlgebra.and',
      title: 'And',
      description: 'Whether both booleans hold, their conjunction.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `min first second`, effect: `first && second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => first && second,
  },
  {
    primitive: {
      name: 'Operation.or',
      declaration: 'Workspace.Box.BooleanAlgebra.or',
      title: 'Or',
      description: 'Whether either boolean holds, their disjunction.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `max first second`, effect: `first || second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => first || second,
  },
  {
    primitive: {
      name: 'Operation.not',
      declaration: 'Workspace.Box.BooleanAlgebra.not',
      title: 'Not',
      description: 'Whether a boolean does not hold, its negation.',
      typeParameters: [],
      inputs: [{ name: 'value', type: { _tag: 'Boolean' } }],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `valueᶜ`, effect: `!value` },
    },
    category: 'booleanAlgebra',
    operate: (value: boolean): boolean => !value,
  },
  {
    primitive: {
      name: 'Operation.implies',
      declaration: 'Workspace.Box.BooleanAlgebra.implies',
      title: 'Implies',
      description: 'Whether the first boolean implies the second, their material implication.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first ⇨ second`, effect: `!first || second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => !first || second,
  },
  {
    primitive: {
      name: 'Operation.exclusiveOr',
      declaration: 'Workspace.Box.BooleanAlgebra.exclusiveOr',
      title: 'Exclusive or',
      description: 'Whether exactly one of the booleans holds, their exclusive or.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `symmDiff first second`, effect: `first !== second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => first !== second,
  },
  {
    primitive: {
      name: 'Operation.equivalent',
      declaration: 'Workspace.Box.BooleanAlgebra.equivalent',
      title: 'Equivalent',
      description: 'Whether the booleans both hold or neither does, their equivalence.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `bihimp first second`, effect: `first === second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => first === second,
  },
  {
    primitive: {
      name: 'Operation.difference',
      declaration: 'Workspace.Box.BooleanAlgebra.difference',
      title: 'Difference',
      description: 'Whether the first boolean holds and the second does not, their difference.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: `first \\ second`, effect: `first && !second` },
    },
    category: 'booleanAlgebra',
    operate: (first: boolean, second: boolean): boolean => first && !second,
  },
  {
    primitive: {
      name: 'Operation.if',
      declaration: 'Workspace.Box.Bool.if',
      title: 'If',
      description:
        'The first of two rational numbers where a condition holds, and the second where it does not.',
      typeParameters: [],
      inputs: [
        { name: 'condition', type: { _tag: 'Boolean' } },
        { name: 'then', type: { _tag: 'Rational' } },
        { name: 'otherwise', type: { _tag: 'Rational' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: {
        lean: `bif condition then «then» else otherwise`,
        effect: `condition ? then : otherwise`,
      },
    },
    category: 'conditional',
    operate: (
      condition: boolean,
      then: Rational.Rational,
      otherwise: Rational.Rational,
    ): Rational.Rational => (condition ? then : otherwise),
  },
];

/** The derived forms of a diagram of signals, each its primitive with the diagram that its box stands for, which the checker unfolds before it compiles a design. */
export const derived: ReadonlyArray<Palette.Derived> = [
  {
    primitive: {
      name: 'Derived.accumulator',
      declaration: '',
      title: 'Accumulator',
      description: 'The running sum of a signal of rational numbers, from 0.',
      typeParameters: [],
      inputs: [{ name: 'input', type: { _tag: 'Rational' } }],
      outputs: [{ name: 'output', type: { _tag: 'Rational' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'input', primitive: 'Wiring.input', values: {} },
      {
        id: 'previous',
        primitive: 'Wiring.delay',
        values: { initial: { numerator: '0', denominator: '1' } },
      },
      { id: 'sum', primitive: 'Operation.add', values: {} },
      { id: 'output', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'input', port: 'signal' }, to: { box: 'sum', port: 'first' } },
      { from: { box: 'previous', port: 'output' }, to: { box: 'sum', port: 'second' } },
      { from: { box: 'sum', port: 'output' }, to: { box: 'output', port: 'signal' } },
      { from: { box: 'sum', port: 'output' }, to: { box: 'previous', port: 'input' } },
    ],
  },
  {
    primitive: {
      name: 'Derived.nand',
      declaration: '',
      title: 'Nand',
      description: 'Whether two booleans do not both hold, the negation of their conjunction.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'first', primitive: 'Wiring.input', values: {} },
      { id: 'second', primitive: 'Wiring.input', values: {} },
      { id: 'operation', primitive: 'Operation.and', values: {} },
      { id: 'negation', primitive: 'Operation.not', values: {} },
      { id: 'output', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'first', port: 'signal' }, to: { box: 'operation', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'operation', port: 'second' } },
      { from: { box: 'operation', port: 'output' }, to: { box: 'negation', port: 'value' } },
      { from: { box: 'negation', port: 'output' }, to: { box: 'output', port: 'signal' } },
    ],
  },
  {
    primitive: {
      name: 'Derived.nor',
      declaration: '',
      title: 'Nor',
      description: 'Whether neither of two booleans holds, the negation of their disjunction.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'first', primitive: 'Wiring.input', values: {} },
      { id: 'second', primitive: 'Wiring.input', values: {} },
      { id: 'operation', primitive: 'Operation.or', values: {} },
      { id: 'negation', primitive: 'Operation.not', values: {} },
      { id: 'output', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'first', port: 'signal' }, to: { box: 'operation', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'operation', port: 'second' } },
      { from: { box: 'operation', port: 'output' }, to: { box: 'negation', port: 'value' } },
      { from: { box: 'negation', port: 'output' }, to: { box: 'output', port: 'signal' } },
    ],
  },
  {
    primitive: {
      name: 'Derived.multiplexer',
      declaration: '',
      title: 'Multiplexer',
      description: 'The first bit where the selector holds, and the second where it does not.',
      typeParameters: [],
      inputs: [
        { name: 'selector', type: { _tag: 'Boolean' } },
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [{ name: 'output', type: { _tag: 'Boolean' } }],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'selector', primitive: 'Wiring.input', values: {} },
      { id: 'first', primitive: 'Wiring.input', values: {} },
      { id: 'second', primitive: 'Wiring.input', values: {} },
      { id: 'negation', primitive: 'Operation.not', values: {} },
      { id: 'chosen', primitive: 'Operation.and', values: {} },
      { id: 'otherwise', primitive: 'Operation.and', values: {} },
      { id: 'or', primitive: 'Operation.or', values: {} },
      { id: 'output', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'selector', port: 'signal' }, to: { box: 'negation', port: 'value' } },
      { from: { box: 'selector', port: 'signal' }, to: { box: 'chosen', port: 'first' } },
      { from: { box: 'first', port: 'signal' }, to: { box: 'chosen', port: 'second' } },
      { from: { box: 'negation', port: 'output' }, to: { box: 'otherwise', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'otherwise', port: 'second' } },
      { from: { box: 'chosen', port: 'output' }, to: { box: 'or', port: 'first' } },
      { from: { box: 'otherwise', port: 'output' }, to: { box: 'or', port: 'second' } },
      { from: { box: 'or', port: 'output' }, to: { box: 'output', port: 'signal' } },
    ],
  },
  {
    primitive: {
      name: 'Derived.halfAdder',
      declaration: '',
      title: 'Half adder',
      description: 'The sum bit and the carry bit of two bits.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
      ],
      outputs: [
        { name: 'sum', type: { _tag: 'Boolean' } },
        { name: 'carry', type: { _tag: 'Boolean' } },
      ],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'first', primitive: 'Wiring.input', values: {} },
      { id: 'second', primitive: 'Wiring.input', values: {} },
      { id: 'exclusiveOr', primitive: 'Operation.exclusiveOr', values: {} },
      { id: 'and', primitive: 'Operation.and', values: {} },
      { id: 'sum', primitive: 'Wiring.output', values: {} },
      { id: 'carry', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'first', port: 'signal' }, to: { box: 'exclusiveOr', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'exclusiveOr', port: 'second' } },
      { from: { box: 'first', port: 'signal' }, to: { box: 'and', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'and', port: 'second' } },
      { from: { box: 'exclusiveOr', port: 'output' }, to: { box: 'sum', port: 'signal' } },
      { from: { box: 'and', port: 'output' }, to: { box: 'carry', port: 'signal' } },
    ],
  },
  {
    primitive: {
      name: 'Derived.fullAdder',
      declaration: '',
      title: 'Full adder',
      description: 'The sum bit and the carry bit of two bits and a carry bit.',
      typeParameters: [],
      inputs: [
        { name: 'first', type: { _tag: 'Boolean' } },
        { name: 'second', type: { _tag: 'Boolean' } },
        { name: 'carryIn', type: { _tag: 'Boolean' } },
      ],
      outputs: [
        { name: 'sum', type: { _tag: 'Boolean' } },
        { name: 'carryOut', type: { _tag: 'Boolean' } },
      ],
      parameters: [],
      leaf: false,
      delay: false,
      source: { lean: ``, effect: `` },
    },
    boxes: [
      { id: 'first', primitive: 'Wiring.input', values: {} },
      { id: 'second', primitive: 'Wiring.input', values: {} },
      { id: 'carryIn', primitive: 'Wiring.input', values: {} },
      { id: 'bits', primitive: 'Derived.halfAdder', values: {} },
      { id: 'withCarry', primitive: 'Derived.halfAdder', values: {} },
      { id: 'or', primitive: 'Operation.or', values: {} },
      { id: 'sum', primitive: 'Wiring.output', values: {} },
      { id: 'carryOut', primitive: 'Wiring.output', values: {} },
    ],
    wires: [
      { from: { box: 'first', port: 'signal' }, to: { box: 'bits', port: 'first' } },
      { from: { box: 'second', port: 'signal' }, to: { box: 'bits', port: 'second' } },
      { from: { box: 'bits', port: 'sum' }, to: { box: 'withCarry', port: 'first' } },
      { from: { box: 'carryIn', port: 'signal' }, to: { box: 'withCarry', port: 'second' } },
      { from: { box: 'bits', port: 'carry' }, to: { box: 'or', port: 'first' } },
      { from: { box: 'withCarry', port: 'carry' }, to: { box: 'or', port: 'second' } },
      { from: { box: 'withCarry', port: 'sum' }, to: { box: 'sum', port: 'signal' } },
      { from: { box: 'or', port: 'output' }, to: { box: 'carryOut', port: 'signal' } },
    ],
  },
];

/** The identity of the image of the checker that the primitives go with, which the checker gives on `/design/capabilities`. */
export const image = '10f145fc7492d84d';
