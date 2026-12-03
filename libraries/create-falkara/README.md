# create-falkara

Falkara builds how brands show up, online and in the room.

The `create-falkara` package powers `npm create falkara`, the starting point for new projects on Falkara products. The products themselves are distributed as packages under the `@falkara` scope.

## Usage

```sh
npm create falkara
```

It asks which product to create, then everything the product needs to know. A product can be named at once, with its flags after `--`:

```sh
npm create falkara workspace -- --name my-project --kind library
```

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

The `create-falkara` package is licensed under [MIT](LICENSE).
