# DeliveryBacktrack

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#deliverybacktrack) · [Adapter](../../../packages/xstate/v6-dpor.cjs) · [Generated](../../../packages/xstate/v6-backtrack-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 4 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 4/4 | 6/6 | 6/6 | 100% | 100% |

## 実行例 / Sequence

[Test: ordinary](../tests/DeliveryBacktrack.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as DeliveryBacktrack
  A->>M: CONSUMED
  M-->>A: Ready / EVENT_UNHANDLED
  A->>M: PICK (conflict=false, ordinary=true)
  M-->>A: Explore / OK
  A->>M: PICK (conflict=false, ordinary=true)
  M-->>A: Explore / EVENT_UNHANDLED
  A->>M: CONSUMED
  M-->>A: Ready / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Ready` | `NOT busy` | [L7](../model/DeliveryBacktrack.dpp#L7) |
| `Reverse` | `busy` | [L8](../model/DeliveryBacktrack.dpp#L8) |
| `Explore` | `busy` | [L9](../model/DeliveryBacktrack.dpp#L9) |
| `Leave` | `busy` | [L10](../model/DeliveryBacktrack.dpp#L10) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Prioritize | `Ready` | `PICK` | `conflict` | `{ busy = true; }` | `Reverse` | [L11](../model/DeliveryBacktrack.dpp#L11) |
| NextChoice | `Ready` | `PICK` | `NOT conflict AND ordinary` | `{ busy = true; }` | `Explore` | [L15](../model/DeliveryBacktrack.dpp#L15) |
| ReturnUp | `Ready` | `PICK` | `NOT conflict AND NOT ordinary` | `{ busy = true; }` | `Leave` | [L19](../model/DeliveryBacktrack.dpp#L19) |
| Reversed | `Reverse` | `CONSUMED` | — | `{ busy = false; }` | `Ready` | [L23](../model/DeliveryBacktrack.dpp#L23) |
| Explored | `Explore` | `CONSUMED` | — | `{ busy = false; }` | `Ready` | [L26](../model/DeliveryBacktrack.dpp#L26) |
| Left | `Leave` | `CONSUMED` | — | `{ busy = false; }` | `Ready` | [L29](../model/DeliveryBacktrack.dpp#L29) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var busy: bool = false;` | A selection is outstanding | [L3](../model/DeliveryBacktrack.dpp#L3) |
| `event PICK(conflict: bool, ordinary: bool);` | Select a branch | [L4](../model/DeliveryBacktrack.dpp#L4) |
| `event CONSUMED;` | Selection handled | [L5](../model/DeliveryBacktrack.dpp#L5) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Ready` | `CONSUMED` | EVENT_UNHANDLED | ordinary |
| `Explore` | `PICK (conflict=false, ordinary=true)` | EVENT_UNHANDLED | ordinary |
| `Ready` | `CONSUMED` | EVENT_UNHANDLED | conflict |
| `Reverse` | `PICK (conflict=true, ordinary=true)` | EVENT_UNHANDLED | conflict |
| `Ready` | `CONSUMED` | EVENT_UNHANDLED | only-conflict |
| `Reverse` | `PICK (conflict=true, ordinary=false)` | EVENT_UNHANDLED | only-conflict |
| `Ready` | `CONSUMED` | EVENT_UNHANDLED | drain |
| `Leave` | `PICK (conflict=false, ordinary=false)` | EVENT_UNHANDLED | drain |

## 要求とテスト / Traceability

[Cases](../tests/DeliveryBacktrack.tests.json) · [Origins](../tests/DeliveryBacktrack.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [DPOR-1](../requirements/delivery-backtrack.md#dpor-1-scheduling-finite-delivery-alternatives) | NextChoice → Explored | ordinary |
| [DPOR-1](../requirements/delivery-backtrack.md#dpor-1-scheduling-finite-delivery-alternatives) | Prioritize → Reversed | conflict |
| [DPOR-1](../requirements/delivery-backtrack.md#dpor-1-scheduling-finite-delivery-alternatives) | Prioritize → Reversed | only-conflict |
| [DPOR-1](../requirements/delivery-backtrack.md#dpor-1-scheduling-finite-delivery-alternatives) | ReturnUp → Left | drain |
