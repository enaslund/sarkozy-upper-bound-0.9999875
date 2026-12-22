module

public import Supplement.SelectedMiddleL20PhysicalRange
public import Sarkozy.SpectralD.CxNonstar
public import Sarkozy.L20Cap.CoreCount

/-! A direct lower bound for the physical chamber normalizer from its
exact odd and even completion counts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Variance.RootMarginal

private theorem leading {P C k : ℝ} (hP : 7<P) (hC : 16*C=P*(P-1)*(P-3)*(P-7)) (hk : 4*k=P-3) :
    1≤  (C*((P-4)*(P-5)))⁻¹ * 2^16 * (k*(k-1)*(P/16)^4) := by
  have d1 : 0<P-1 := by linarith
  have d3 : 0<P-3 := by linarith
  have d4 : 0<P-4 := by linarith
  have d5 : 0<P-5 := by linarith
  have d7 : 0<P-7 := by linarith
  have p0 : 0<P := by linarith
  have he : (C*((P-4)*(P-5)))⁻¹ * 2^16 * (k*(k-1)*(P/16)^4)=P^3/((P-1)*(P-4)*(P-5)) := by
    rw [show C=P*(P-1)*(P-3)*(P-7)/16 by linarith,show k=(P-3)/4 by linarith]
    field_simp [p0.ne',d1.ne',d3.ne',d4.ne',d5.ne',d7.ne']; ring
  rw [he,le_div_iff₀ (by positivity),one_mul,pow_succ,pow_two]
  gcongr <;> linarith

variable {p : ℕ} [Fact p.Prime]
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem mass_lower (h3 : p%4=3) (hp : 4096≤ p) (h6 : 6≤ Fintype.card (ZMod p))
    (w : WeilBound (ZMod p)) :
    Sarkozy.Variance.RootMarginal.lowerProd (q p) (r p)*
      ((1-upsMinus (q p) (r p))*(1-upsMinus (q p) (r p)-16*q p))≤  L20Cap.Z0 h6 := by
  let b : PairT (ZMod p) := Classical.choice inferInstance
  let k : ℝ := (Odd.successors b).card
  let t := ((p:ℝ)/16)^2
  let s := Sarkozy.Variance.RootMarginal.lowerProd (q p) (r p)
  let d := (1-upsMinus (q p) (r p))*(1-upsMinus (q p) (r p)-16*q p)
  have hp0 : (7:ℝ)<p := by exact_mod_cast (show 7<p by omega)
  have hP : 0<(p:ℝ) := by linarith
  have hq : 0<q p := by unfold q; positivity
  have hr : 0≤ r p := by unfold r; positivity
  obtain ⟨_,hd,hd',_⟩ := rootMarginal_denoms_pos hq hr (factors hp).1
  have hd0 : 0≤ d := (mul_pos hd hd').le
  have hs : 0≤ s := (rootMarginal_lowerProd_pos hq (factors hp)).le
  have ht : 0<t := by unfold t; positivity
  have hO : 0<((odd b).card:ℝ) := odd_pos h3 hp w b
  have hC : 0<(Fintype.card (CoreT (ZMod p)):ℝ) := by exact_mod_cast Fintype.card_pos
  have h4 : 0<(p:ℝ)-4 := by linarith
  have h5 : 0<(p:ℝ)-5 := by linarith
  have hsc : 0≤ scale p := by unfold scale; positivity
  have hk : 4*k=(p:ℝ)-3 := by unfold k; exact_mod_cast Odd.common_count h3 b
  have hlead : 1≤ scale p*(k*(k-1)*((p:ℝ)/16)^4) := leading hp0 (card_coreT h3) hk
  have ho : k*(k-1)*t*d≤ ((odd b).card:ℝ) := Odd.total_lower h3 w b rfl rfl (factors hp).1
  have hc (x : Space p) : s*(((odd b).card:ℝ)*t)≤ (count x:ℝ) :=
    (le_div_iff₀ (mul_pos hO ht)).mp (count_range hp h3 w b x).1
  rw [raw_mass h3 h6]
  change s*d≤ _
  calc _ = 1*(s*d) := (one_mul _).symm
       _ ≤  (scale p*(k*(k-1)*((p:ℝ)/16)^4))*(s*d) := mul_le_mul_of_nonneg_right hlead (mul_nonneg hs hd0)
       _ = scale p*(s*((k*(k-1)*t*d)*t)) := by unfold t; ring
       _ ≤  scale p*(s*(((odd b).card:ℝ)*t)) := by gcongr
       _ ≤  _ := mul_le_mul_of_nonneg_left ((halfLaw h6).const_le_expect hc) hsc

/-- On the whole selected middle range the raw chamber normalizer exceeds 0.9. -/
theorem mass_nine_tenths (hp : 2^24≤ p) (h3 : p%4=3) (h6 : 6≤ Fintype.card (ZMod p))
    (w : WeilBound (ZMod p)) : 9/10≤  L20Cap.Z0 h6 := by
  have hP : (16777216:ℝ)≤ p := by exact_mod_cast hp
  have hP0 : 0<(p:ℝ) := by linarith
  have hRt : (4096:ℝ)≤ Real.sqrt p := (Real.le_sqrt (by norm_num) hP0.le).2 (by norm_num; exact hp)
  have hq : 0<q p := by unfold q; positivity
  have hr : 0≤ r p := by unfold r; positivity
  have hQ : q p≤ 1/16777216 := one_div_le_one_div_of_le (by norm_num) hP
  have hR : r p≤ 1/4096 := one_div_le_one_div_of_le (by norm_num) hRt
  have ha := rootMarginal_aP_mono hq hr hQ hR (by norm_num [upsTimes] : 0<1-upsTimes (1/16777216) (1/4096)-16*(1/16777216))
  have ha1 : aP (q p) (r p)≤ 1/10000 := ha.trans (by norm_num [aP,upsPlus,upsMinus])
  apply le_trans _ (mass_lower h3 (by omega) h6 w)
  unfold Sarkozy.Variance.RootMarginal.lowerProd upsMinus upsTimes
  have h1 : 0≤ 1-(11*r p+102*q p) := by linarith
  have h2 : 0≤ 1-(11*r p+102*q p)-16*q p := by linarith
  have h3' : 0≤ 1-24*aP (q p) (r p) := by linarith
  calc (9/10:ℝ) ≤  ((99/100)*(99/100)*(99/100))*((99/100)*(99/100)) := by norm_num
       _ ≤  _ := by gcongr <;> first | positivity | linarith

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
