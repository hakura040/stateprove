# DeliveryBinding

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#deliverybinding) · [Adapter](../../../packages/xstate/v6-binding.cjs) · [Generated](../../../packages/xstate/v6-binding-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 2 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 3/3 | 3/3 | 6/6 | 100% | 100% |

## 実行例 / Sequence

[Test: pin](../tests/DeliveryBinding.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as DeliveryBinding
  A->>M: OBSERVE (triggered=false, present=true)
  M-->>A: Waiting / OK
  A->>M: OBSERVE (triggered=false, present=false)
  M-->>A: Waiting / OK
  A->>M: OBSERVE (triggered=true, present=true)
  M-->>A: Bound / OK
  A->>M: OBSERVE (triggered=true, present=false)
  M-->>A: Bound / EVENT_UNHANDLED
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Waiting` | `NOT pinned` | [L6](../model/DeliveryBinding.dpp#L6) |
| `Bound` | `pinned` | [L7](../model/DeliveryBinding.dpp#L7) |
| `Missing` | `NOT pinned` | [L8](../model/DeliveryBinding.dpp#L8) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Wait | `Waiting` | `OBSERVE` | `NOT triggered` | — | `internal` | [L9](../model/DeliveryBinding.dpp#L9) |
| Pin | `Waiting` | `OBSERVE` | `triggered AND present` | `{ pinned = true; }` | `Bound` | [L12](../model/DeliveryBinding.dpp#L12) |
| Reject | `Waiting` | `OBSERVE` | `triggered AND NOT present` | — | `Missing` | [L16](../model/DeliveryBinding.dpp#L16) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var pinned: bool = false;` | Recipient identity recorded | [L3](../model/DeliveryBinding.dpp#L3) |
| `event OBSERVE(triggered: bool, present: bool);` | Observe a stable snapshot | [L4](../model/DeliveryBinding.dpp#L4) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Bound` | `OBSERVE (triggered=true, present=false)` | EVENT_UNHANDLED | pin |
| `Missing` | `OBSERVE (triggered=true, present=true)` | EVENT_UNHANDLED | miss |

## 要求とテスト / Traceability

[Cases](../tests/DeliveryBinding.tests.json) · [Origins](../tests/DeliveryBinding.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [BIND-1](../requirements/delivery-binding.md#bind-1-pin-a-child-after-the-designated-delivery) | Wait → Wait → Pin | pin |
| [BIND-1](../requirements/delivery-binding.md#bind-1-pin-a-child-after-the-designated-delivery) | Wait → Wait → Reject | miss |
