# falkara

Falkara builds how brands show up, online and in the room.

The `falkara` package provides the `falkara` command, the command line for every Falkara product. The products themselves are distributed as packages under the `@falkara` scope.

## Usage

```sh
npx falkara
```

Each product is a group of commands of its own. Falkara Workspace is `falkara workspace`:

```sh
npx falkara workspace create
npx falkara workspace export <design>
npx falkara workspace edit
```

`create` scaffolds a new Workspace project, `export` writes a diagram of signals as its program, and `edit` serves the editor and its checker on this machine.

A diagram that names a package, a library or a private one, is exported as that package: a directory named after it beside the diagram, or the one `-d` gives, with the program, its test and the root of the package in `src/`, written anew on every export, and the files of a fresh project of its kind, written once, its `package.json` depending on `@falkara/simulation`.

## Requirements

| Requirement      | Supported                              |
| ---------------- | -------------------------------------- |
| Operating system | macOS, Linux, or Windows               |
| Node.js          | `^22.11.0 \|\| ^24.11.0 \|\| ^26.13.0` |

## Links

- [Website](https://falkara.com): the home of Falkara.
- [Source](https://github.com/falkara/workspace): the repository of Falkara, with source code and issues.
- [Packages](https://npmjs.com/org/falkara): the npm organization of Falkara, with every published package.

## License

The `falkara` package is licensed under [MIT](LICENSE).
