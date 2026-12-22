module

public import Supplement.FarBandPlanFastSound

/-! Exact agreement of the natural-endpoint recurrence with the signed dyadic
cell replay, including the reciprocal guard at every step. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed.Fast

private structure ConfigEnc (c : Config) (cfg : FarConfig) : Prop where
  width : Enc c.width farWidth
  fade : Enc c.fade farFade
  invN : Enc c.invN cfg.invN
  growth : Enc c.growth cfg.growth
  left : Enc c.left cfg.left
  right : Enc c.right cfg.right
  density : Enc c.density cfg.density
  edge : Enc c.edge cfg.edge

private structure StateEnc (s : State) (old : FarState) : Prop where
  u : Enc s.u old.u
  pos : 0 < s.u.lo
  invU : Enc s.invU old.invU
  radius : Enc s.radius old.radius
  price : Enc s.price old.price
  previous : Enc s.previous old.previous
  total : Enc s.total old.total

private theorem config_enc {c : Config} {cfg : FarConfig} (hc : config cfg = some c) :
    ConfigEnc c cfg := by
  simp only [config, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
  obtain ⟨a,ha,b,hb,e,he,f,hf,g,hg,h,hh,i,hi,j,hj,rfl⟩ := hc
  exact ⟨enc_read ha, enc_read hb, enc_read he, enc_read hf,
    enc_read hg, enc_read hh, enc_read hi, enc_read hj⟩

private theorem state_enc {s : State} {old : FarState} (hs : state old = some s) :
    StateEnc s old := by
  rw [state] at hs
  obtain ⟨u,hu,hs⟩ := Option.bind_eq_some_iff.mp hs
  by_cases hzero : u.lo = 0
  · simp [hzero] at hs
  · simp only [hzero, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hs
    obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,rfl⟩ := hs
    exact ⟨enc_read hu, Nat.pos_of_ne_zero hzero, enc_read ha, enc_read hb,
      enc_read hc, enc_read hd, enc_read he⟩

private theorem step_enc {cfg : FarConfig} {c : Config} {s : State} {old : FarState}
    (hc : ConfigEnc c cfg) (hs : StateEnc s old) (d : ℕ) :
    StateEnc (step c d s) (farStep cfg d old) := by
  have hv := enc_add hs.u hc.width
  have hpos : 0 < (addI s.u c.width).lo := by
    change 0 < s.u.lo + c.width.lo
    exact Nat.add_pos_left hs.pos _
  have hinv := enc_inv hv hpos
  have hg := enc_mul hs.price hc.invN
  have hj := enc_jump hg hs.previous
  have hr := enc_mul (enc_mul hs.price hs.radius) hs.radius
  have hm := enc_mul (enc_mul hc.density hg) (enc_add (enc_mul hc.left hs.invU) (enc_mul hc.right hinv))
  have he := enc_mul (enc_mul hc.edge hj) hs.invU
  have cost := enc_mul (enc_pow hs.radius (d-2)) (enc_add (enc_add hr hm) he)
  exact ⟨hv, hpos, hinv, enc_mul hs.radius hc.fade, enc_mul hs.price hc.growth, hg, enc_add hs.total cost⟩

private theorem advance_enc {cfg : FarConfig} {c : Config} (hc : ConfigEnc c cfg) (d len : ℕ)
    {s : State} {old : FarState} (hs : StateEnc s old) :
    StateEnc (advance c d len s) (farAdvance cfg d len old) := by
  induction len generalizing s old with
  | zero => exact hs
  | succ len ih => exact ih (step_enc hc hs d)

/-- A successful optimized replay returns precisely the upper dyadic numerator
of the signed replay of the same block. -/
theorem block_eq_upper {b prevN n d start len u : ℕ} (hu : block b prevN n d start len = some u) :
    ∃ x : Box, farBlock b prevN n d start len = some x ∧ x.u = (u : ℤ) := by
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu
  obtain ⟨c,hc,s,hs,rfl⟩ := hu
  exact ⟨_, (advance_enc (config_enc hc) d len (state_enc hs)).total.eq_some, rfl⟩

/-- The returned integer is an outward upper endpoint in units of the common
dyadic grid. This form composes with integer comparisons of subtotal witnesses. -/
theorem le_block_upper {b prevN n d start len u : ℕ} {x : ℝ}
    (hx : Fits (farBlock b prevN n d start len) x)
    (hu : block b prevN n d start len = some u) : x ≤ (u:ℝ) / grid := by
  obtain ⟨z,hz,he⟩ := block_eq_upper hu
  rw [hz] at hx
  simpa only [val, he, Int.cast_natCast, D] using hx.2

end Sarkozy.RecordInduction.ChargeIntervals.Fixed.Fast
