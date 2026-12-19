# DeliveryPlan

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#deliveryplan) · [Adapter](../../../packages/xstate/v6-auto.cjs) · [Generated](../../../packages/xstate/v6-plan-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 4 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 5/5 | 7/7 | 12/12 | 100% | 100% |

## 実行例 / Sequence

[Test: witness](../tests/DeliveryPlan.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as DeliveryPlan
  A->>M: PLAN (reduce=true)
  M-->>A: Probe / OK
  A->>M: PROBED (hit=true)
  M-->>A: Done / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Idle` | `NOT retried` | [L9](../model/DeliveryPlan.dpp#L9) |
| `Probe` | `NOT retried` | [L10](../model/DeliveryPlan.dpp#L10) |
| `Reduced` | `NOT retried` | [L11](../model/DeliveryPlan.dpp#L11) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| ChooseReduced | `Idle` | `PLAN` | `reduce` | — | `Probe` | [L14](../model/DeliveryPlan.dpp#L14) |
| ChooseBreadth | `Idle` | `PLAN` | `NOT reduce` | — | `Breadth` | [L17](../model/DeliveryPlan.dpp#L17) |
| Witness | `Probe` | `PROBED` | `hit` | — | `Done` | [L20](../model/DeliveryPlan.dpp#L20) |
| Continue | `Probe` | `PROBED` | `NOT hit` | — | `Reduced` | [L23](../model/DeliveryPlan.dpp#L23) |
| Restart | `Reduced` | `RESULT` | `retry` | `{ retried = true; }` | `Breadth` | [L26](../model/DeliveryPlan.dpp#L26) |
| Accept | `Reduced` | `RESULT` | `NOT retry` | — | `Done` | [L30](../model/DeliveryPlan.dpp#L30) |
| Finish | `Breadth` | `RESULT` | — | — | `Done` | [L33](../model/DeliveryPlan.dpp#L33) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var retried: bool = false;` | Restarted from the root | [L4](../model/DeliveryPlan.dpp#L4) |
| `event PLAN(reduce: bool);` | Classify the batch | [L5](../model/DeliveryPlan.dpp#L5) |
| `event PROBED(hit: bool);` | Shallow witness check completed | [L6](../model/DeliveryPlan.dpp#L6) |
| `event RESULT(retry: bool);` | Evaluate a search outcome | [L7](../model/DeliveryPlan.dpp#L7) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Idle` | `PROBED (hit=false)` | EVENT_UNHANDLED | breadth |
| `Idle` | `RESULT (retry=true)` | EVENT_UNHANDLED | breadth |
| `Breadth` | `PROBED (hit=true)` | EVENT_UNHANDLED | breadth |
| `Breadth` | `PLAN (reduce=false)` | EVENT_UNHANDLED | breadth |
| `Done` | `PLAN (reduce=true)` | EVENT_UNHANDLED | breadth |
| `Done` | `RESULT (retry=true)` | EVENT_UNHANDLED | breadth |
| `Done` | `PROBED (hit=true)` | EVENT_UNHANDLED | breadth |
| `Probe` | `PLAN (reduce=true)` | EVENT_UNHANDLED | reduced |
| `Probe` | `RESULT (retry=true)` | EVENT_UNHANDLED | reduced |
| `Reduced` | `PROBED (hit=true)` | EVENT_UNHANDLED | reduced |
| `Reduced` | `PLAN (reduce=false)` | EVENT_UNHANDLED | reduced |
| `Done` | `PLAN (reduce=true)` | EVENT_UNHANDLED | reduced |
| `Done` | `RESULT (retry=true)` | EVENT_UNHANDLED | reduced |
| `Probe` | `PLAN (reduce=true)` | EVENT_UNHANDLED | fallback |
| `Probe` | `RESULT (retry=true)` | EVENT_UNHANDLED | fallback |
| `Reduced` | `PROBED (hit=true)` | EVENT_UNHANDLED | fallback |
| `Reduced` | `PLAN (reduce=false)` | EVENT_UNHANDLED | fallback |
| `Done` | `PLAN (reduce=true)` | EVENT_UNHANDLED | fallback |
| `Done` | `RESULT (retry=true)` | EVENT_UNHANDLED | fallback |

## 要求とテスト / Traceability

[Cases](../tests/DeliveryPlan.tests.json) · [Origins](../tests/DeliveryPlan.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [PLAN-1](../requirements/delivery-plan.md#plan-1-delivery-search-selection) | ChooseBreadth → Finish | breadth |
| [PLAN-1](../requirements/delivery-plan.md#plan-1-delivery-search-selection) | ChooseReduced → Continue → Accept | reduced |
| [PLAN-1](../requirements/delivery-plan.md#plan-1-delivery-search-selection) | ChooseReduced → Continue → Restart → Finish | fallback |
| [PLAN-2](../requirements/delivery-plan.md#plan-2-shallow-counterexamples) | ChooseReduced → Witness | witness |
