# DPP 1.0 language reference

[Guides](index.en.md)

**English** · [日本語](dpp-language.md) · [First proof](first-proof.en.md) · [V53 implementation](../packages/dpp/src/v53-engine.cjs)

DPP (D+++) describes hierarchical state machines, timers and safety conditions. A state invariant is a boolean expression that must hold whenever the state is active at a stable operation boundary.

## 1. File structure

Use one model per file. Start with the exact header `language dpp 1.0;`. The single-file verifier cannot resolve imports. Both `// line comments` and `/* block comments */` are valid. Here is a complete file.

```dpp
language dpp 1.0;
model Ready {
  initial Idle;
  state Idle {}
}
```

## 2. Model declarations

Declarations can appear in any order. In the syntax below, brackets indicate optional syntax and are not part of the input.

|Declaration|Syntax|Meaning|
|---|---|---|
|Enumeration|`enum Mode { Manual; Auto; }`|At least one member. End each with a semicolon.|
|Input|`input ready: bool = false;`|Supplied externally through start, setInputs or dispatch. Read-only inside the model.|
|Variable|`var count: int = 0;`|Writable in action, entry and exit blocks.|
|Constant|`const Limit: duration = 500ms;`|Constant expression. References must be acyclic.|
|Event|`event RESET;` or `event START(speed: real, mode: Mode);`|Comma-separated parameters available by name in the guard and action.|
|Initial state|`initial Drive;`|Exactly one top-level state, named directly.|
|State|`state Drive { ... }`|A composite or leaf state.|
|External transition|`transition Id from Source on Trigger external to TargetPath priority Prio { [guard Expr;] [action { ... }] }`|Exits and enters states according to the target.|
|Internal transition|`transition Id from Source on Trigger internal priority Prio { [guard Expr;] [action { ... }] }`|Runs the action without exiting or reentering the state.|

Initialize variables and inputs with a literal of the declared type, a signed numeric literal or a qualified enum member. Use const for computed constants. Declare transitions directly inside the model. Always include a priority and a body, even an empty `{}`. Put the guard before the action.

## 3. State members

The following fragment assumes a model variable count.

~~~text
state Drive {
  initial Idle;
  timer watchdog;
  entry { start Drive.watchdog for 500ms; }
  exit { cancel Drive.watchdog; }
  invariant count >= 0;
  state Idle {}
  state Running {}
}
~~~

A composite state requires exactly one initial child. Name a direct child without its parent prefix. A leaf cannot specify an initial child. A timer belongs to the declaring state and is automatically canceled when that state exits. The timer path includes the full owner path. Entry runs from parent to child and exit runs from child to parent.

Use `invariant nonnegative: count >= 0;` to include a name in failure messages. Each state accepts one invariant. Combine conditions with `AND`.

After an operation settles, the engine checks the active leaf and all active ancestors. A false invariant produces INVARIANT_FALSE and a counterexample when reachable.

## 4. Paths, sources, triggers and priority

Write a path from a top-level state with dots, such as `Drive.Running`. Omit the model name.

|Source|Matches|
|---|---|
|`*`|All leaves|
|`Drive`|Drive itself and all descendants|
|`Drive.*`|Descendants only|

A trigger is a declared event, `auto` for an automatic transition, or a timer expiration such as `timeout(Drive.watchdog)`. An enabled automatic transition fires as the machine settles.

The engine ranks enabled candidates by priority (interrupt > high > normal > low), then source path depth, then specificity (a named path beats the same path with .*). A tie at the top produces TRANSITION_AMBIGUOUS. Declaration order does not break the tie.

## 5. Statements

Use the following forms in action, entry or exit. Only a var can be assigned. Statements execute in order.

~~~text
count = count + 1;
start Drive.watchdog for 500ms;
cancel Drive.watchdog;
~~~

## 6. Types, operators and functions

|Type|Examples|Rules|
|---|---|---|
|bool|`true`, `false`|Lowercase literals|
|int|`0`, `42`, `-10`|Safe integers from −9007199254740991 to 9007199254740991|
|real|`0.0`, `1.5`, `1e-3`, `PI`|Use 0.0 for real zero. Convert int explicitly with to_real.|
|string|`"hello\n"`|Escapes include `\"`, `\\`, `\n`, `\r` and `\t`|
|duration|`10us`, `500ms`, `2s`, `1min`|Nonnegative integer microseconds. No space before the unit.|
|Declared enum|`Mode.Manual`|Qualify the member with its type.|

Precedence increases from left to right across groups.

~~~text
OR | XOR | AND | == != | < <= > >= | + - | * / % | unary NOT + -
~~~

Use uppercase logical operators. JavaScript &&, || and ! are invalid here. Write `0 <= x AND x <= 10` for an inclusive range. Comparisons cannot be chained. Integers support +, −, * and %. Reals support +, −, * and /. Durations support + and −. Use == for equality and = for assignment.

Built-ins include `to_real(i)`, `abs(x)`, `min(a,b)`, `max(a,b)`, `floor(r)`, `ceil(r)`, `round(r)`, `sqrt(r)`, `pow(a,b)`, `sin(r)`, `cos(r)` and `tan(r)`. Floor, ceil and round return integers. Round resolves ties away from zero. Solver support depends on the expression and numeric profile.

## 7. V53 operation semantics and proof scope

1. `start(inputs)` initializes values and enters the path from the top-level initial state to the leaf. It settles automatic transitions, then checks invariants.
2. `dispatch(event, args, inputs)` selects the highest-ranked enabled transition. External transitions run exits, the action and entries, in that order. Automatic transitions settle before the invariant check. EVENT_UNHANDLED and EVENT_GUARD_REJECTED are normal rejections that leave the state unchanged.
3. `advance(d)` processes due timers by increasing deadline, breaking ties by timer name in UTF-8 order. An unhandled timeout is an error.

The mathematical safety check covers the modeled operations, inputs and supported expressions. It checks for invariant violations, ambiguous transitions, automatic loops without progress, division by zero and unhandled timeouts. PROVED_EXACT_REALS uses exact real arithmetic and does not guarantee identical floating-point behavior. A separate check examines 53-bit integer and duration safety. Inspect overflow.result. NONE rules out overflow within the checked scope. NOT_EXCLUDED leaves it unresolved. SKIPPED means the check was omitted. UNKNOWN cannot establish safety. For CI see the [worked example](first-proof.en.md).

Even when a mathematical invariant is PROVED, `overflow.result` can be `FOUND`. The CLI exits with code 1 in this case. When present, `overflow.witness.firstUnsafeDispatch` gives the first unsafe operation as a decimal string. An `INDUCTIVE_PATH` verifies a repeated segment by induction. A `REPLAYED_PATH` was executed. When XState actor confirmation is requested and a compressed path exceeds the replay limit, the result is `UNKNOWN` with code `REPLAY_LIMIT`.

## 8. Bounded counter

Save this as BoundedCounter.dpp. The guard prevents an increment at ten. RESET remains available.

```dpp
language dpp 1.0;

model BoundedCounter {
  var count: int = 0;
  event INC;
  event RESET;

  initial S;
  state S {
    invariant count >= 0 AND count <= 10;
  }

  transition Inc from S on INC internal priority normal {
    guard count < 10;
    action { count = count + 1; }
  }
  transition Reset from S on RESET internal priority normal {
    action { count = 0; }
  }
}
```

~~~sh
node packages/cli/bin/stateprove.cjs BoundedCounter.dpp --lang en --verify-cert
~~~
