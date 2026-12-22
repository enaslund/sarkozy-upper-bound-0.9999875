module

public import Supplement.SelectedMiddleRootTiltTriangleEstimates

/-! Integrating out one passive coordinate of the physical layer trace score.
The second moment is within 7/p of one for every fixed active input, including
the two possible coincidences with a fixed output label. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.PositiveRoots
variable {p : ℕ} [Fact p.Prime]

private noncomputable def triple (a b c z : ZMod p) := chi (z-a)*chi (z-b)*chi (z-c)

private theorem score_conv (a b c d : ZMod p) :
    pairScore (a,b) (c,d)=(∑ z,triple a b c z*chi (z-d))/Real.sqrt (p:ℝ) := by
  rw [pairScore,ZMod.card]
  congr 1
  exact sum_congr rfl fun z _ => by dsimp only [triple,psiP]; ring

private theorem repeated (hF : ringChar (ZMod p)≠2) (a b : ZMod p) :
    |∑ z, triple a b a z| ≤ 1 := by
  have e (z : ZMod p) : triple a b a z=chi (z-b) - (if z=a then chi (z-b) else 0) := by
    change chi (z-a)*chi (z-b)*chi (z-a)=_
    rw [show chi (z-a)*chi (z-b)*chi (z-a)=chi (z-a)^2*chi (z-b) by ring,chi_sub_sq]
    by_cases h : z=a
    · subst z; simp
    · simp [h,Ne.symm h]
  simp only [e,sum_sub_distrib,sum_chi_shift hF,sum_ite_eq',mem_univ,↓reduceIte,zero_sub,abs_neg]
  exact abs_chi_le_one _

private theorem cubic (h3 : p%4=3) (w : WeilBound (ZMod p)) {a b : ZMod p} (hab : a≠b) (c : ZMod p) :
    |∑ z,triple a b c z|≤2*Real.sqrt (p:ℝ) := by
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs : 1≤Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  by_cases ha : a=c
  · subst c; exact (repeated hF a b).trans (by linarith only [hs])
  by_cases hb : b=c
  · subst c
    have he (z : ZMod p) : triple a b b z=triple b a b z := by unfold triple; ring
    simp only [he]; exact (repeated hF b a).trans (by linarith only [hs])
  simpa only [ZMod.card,triple] using sum_chi3 w hab ha hb

private theorem energy_triple (a b c : ZMod p) :
    (p:ℝ)-3 ≤ ∑ z,(triple a b c z)^2 ∧ ∑ z,(triple a b c z)^2 ≤ p := by
  let k (a z : ZMod p) := if z=a then (1:ℝ) else 0
  have e (z : ZMod p) : 1-k a z-k b z-k c z ≤ (triple a b c z)^2 ∧ (triple a b c z)^2 ≤ 1 := by
    simp only [triple,mul_pow,chi_sub_sq,k]
    simp only [eq_comm (a:=a) (b:=z),eq_comm (a:=b) (b:=z),eq_comm (a:=c) (b:=z)]
    split_ifs <;> norm_num
  have lo := sum_le_sum (s:=univ) (fun z _ => (e z).1)
  have hi := sum_le_sum (s:=univ) (fun z _ => (e z).2)
  simp only [k,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,sum_ite_eq',
    mem_univ,↓reduceIte] at lo hi
  exact ⟨by linarith only [lo],hi⟩

/-- Exact zero for the first moment, and the centered 7q estimate for the
second moment, without any restriction on the third label c. -/
theorem score_moments (h3 : p%4=3) (w : WeilBound (ZMod p)) {a b : ZMod p} (hab : a≠b) (c : ZMod p) :
    let U := FiniteLaw.uniform (ZMod p)
    U.expect (fun d => pairScore (a,b) (c,d))=0 ∧
      |U.expect (fun d => (pairScore (a,b) (c,d))^2)-1|≤7/(p:ℝ) := by
  have hF : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let T := triple a b c
  have raw := sum_conv_sq_eq hF T
  rw [ZMod.card] at raw
  obtain ⟨hlo,hhi⟩ := energy_triple a b c
  have hcube := pow_le_pow_left₀ (abs_nonneg _) (cubic h3 w hab c) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hp.le] at hcube
  dsimp only
  simp only [FiniteLaw.expect_uniform,ZMod.card,score_conv]
  constructor
  · rw [←sum_div,sum_comm]
    simp only [←mul_sum,sum_chi_sub hF,mul_zero,sum_const_zero,zero_div]
  · simp only [div_pow,Real.sq_sqrt hp.le,←sum_div]
    change |((∑ d,(∑ z,T z*chi (z-d))^2)/(p:ℝ))/(p:ℝ)-1|≤7/(p:ℝ)
    rw [raw,abs_le]
    constructor
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hlo hp.le,hcube]
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hhi hp.le,sq_nonneg (∑ z,T z),hp]

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
