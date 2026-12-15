'use strict';
const dpp = require('@stateprove/dpp');

// Only report a final step reproduced by a clean V53 session.
function explain(source, result) {
  const steps = result.replay;
  if (result.result !== 'FAILS' || !steps?.length || steps[0].op !== 'start') return null;
  const session = dpp.createV53StepEngineFactory(source).createSession();
  let previous, remaining = 10000;
  for (const [i,s] of steps.entries()) {
    const count = s.times ?? 1;
    if (!Number.isSafeInteger(count) || count < 1 || count > remaining) return null;
    remaining -= count;
    if (s.op === 'dispatch' && s.inputs && !session.setInputs(s.inputs).ok) return null;
    for (let j=0;j<count;j++) {
      const before = i ? session.snapshot() : null;
      let r;
      if (s.op === 'start') r = session.start(s.inputs || {});
      else if (s.op === 'dispatch') r = session.dispatch(s.event,s.args || {});
      else if (s.op === 'advance') r = session.advance(s.d);
      else if (s.op === 'setInputs') r = session.setInputs(s.inputs || {});
      else return null;
      if (!r.ok) {
        if (r.rejected || i !== steps.length-1 || r.code !== result.code) return null;
        const repeated = s.op === 'dispatch' && previous === s.event;
        return {step:i+1, operation:s.op, event:s.event, code:r.code,
          before:before && {state:before.leafState, variables:before.variables},
          suggestion:repeated ? '同名イベントが連続しました。再送時のガードと二重更新を確認してください。'
            : s.op==='advance' ? '期限到達時の遷移と状態離脱時のタイマー取消を確認してください。'
            : !i ? '初期値と初期状態の entry を確認してください。'
            : '直前の値と遷移時の代入を不変条件と照合してください。'};
      }
      previous = s.event;
    }
  }
  return null;
}
module.exports = {explain};
