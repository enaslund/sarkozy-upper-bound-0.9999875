module

public import Supplement.SelectedUpperELFrame
public import Sarkozy.SpectralC.CondExp
public import Sarkozy.SpectralD.StarMatrixNorm
public import Sarkozy.SpectralD.OverlapPair

/-! Conditional expectation and physical feature adjoints on an observed EL22 coordinate set. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Observed

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Fintype U] [DecidableEq U]

def Observable (O : Finset U) (g : (U → ZMod p) → ℂ) := ∀ x y, agree O x y → g x = g y

private theorem cond_mean (μ : (U → ZMod p) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (O : Finset U)
    (K : (U → ZMod p) → ℂ) :
    ∑ x, (μ x:ℂ)*condE μ O K x = ∑ x, (μ x:ℂ)*K x := by
  have block (x) : (μ x:ℂ)*condE μ O K x =
      ∑ y, (if agree O y x then ((μ x/cmass μ O x:ℝ):ℂ) * ((μ y:ℂ)*K y) else 0) := by
    unfold condE
    rw [div_eq_mul_inv,←mul_assoc,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro y _
    by_cases he : agree O x y
    · rw [ite_eq_left he,ite_eq_left (agree_comm.mp he)]
      push_cast
      ring
    · rw [ite_eq_right he,ite_eq_right (fun h => he (agree_comm.mpr h))]
      ring
  simp_rw [block]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have he : ∀ x, (if agree O y x then ((μ x/cmass μ O x:ℝ):ℂ) * ((μ y:ℂ)*K y) else 0) =
      ((if agree O y x then μ x/cmass μ O x else 0:ℝ):ℂ)*((μ y:ℂ)*K y) := by
    intro x
    split_ifs <;> simp
  simp_rw [he]
  rw [←sum_mul,←Complex.ofReal_sum]
  by_cases h : cmass μ O y=0
  · have hy : μ y=0 := le_antisymm (h ▸ mu_le_cmass μ hμ O y) (hμ y)
    simp [hy]
  · rw [sum_class_div μ O y h]
    simp

theorem observable_pairing (μ : (U → ZMod p) → ℝ) (hμ : ∀ x,0 ≤ μ x) (O : Finset U)
    (g F : (U → ZMod p) → ℂ) (hg : Observable O g) :
    ∑ x, (μ x:ℂ)*(conj (F x)*g x) = ∑ x, (μ x:ℂ)*(conj (condE μ O F x)*g x) := by
  rw [←cond_mean μ hμ O (fun x => conj (F x)*g x)]
  apply sum_congr rfl
  intro x _
  congr 1
  unfold condE
  rw [map_div₀,map_sum,Complex.conj_ofReal,div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : agree O x y
  · rw [ite_eq_left h,ite_eq_left h,map_mul,Complex.conj_ofReal,hg x y h]
    ring
  · rw [ite_eq_right h,ite_eq_right h,map_zero,zero_mul]

private theorem cond_scale (μ : (U → ZMod p) → ℝ) (O : Finset U) (k : ℂ)
    (F : (U → ZMod p) → ℂ) (x : U → ZMod p) :
    condE μ O (fun y => k * F y) x = k * condE μ O F x := by
  unfold condE
  rw [←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

def Visible (O : Finset Site) : Frame.Index → Prop
  | .inl j => j ∈ O
  | .inr S => S.val ⊆ O

instance (O : Finset Site) (a : Frame.Index) : Decidable (Visible O a) := by
  cases a <;> unfold Visible <;> infer_instance

theorem hidden_energy (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (O : Finset Site)
    (a : Frame.Index) (ha : ¬Visible O a) (h : ZMod p → ℂ) (hh : meanC h = 0) :
    ∑ x, (D.halfLaw hne).weight x*‖condE (D.halfLaw hne).weight O
      (kerMap (StarMatrix.featKer Frame.pairs a) h) x‖^2 ≤ (17/(p:ℝ))*l2sq h := by
  let μ := (D.halfLaw hne).weight
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  have hP : (17:ℝ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
  have hp0 : 0 < (p:ℝ) := by linarith
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hq : (p:ℝ)⁻¹ ≤ 1/17 := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hP
  have hb : (p:ℝ)⁻¹*(17-1)/(1-(p:ℝ)⁻¹) ≤ 17/p := by
    have h' : (17-1)/(1-(p:ℝ)⁻¹) ≤ 17 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (by convert mul_le_mul_of_nonneg_left h' hq0 using 1 <;> ring)
  rcases a with j|S
  · have hj : j ∉ O := ha
    have e := hidden_feature_vert (by omega) hp3 μ h0 h1 hinv O j hj (Frame.pivot hp hW hne j) h hh
    rw [show kerMap (StarMatrix.featKer Frame.pairs (.inl j)) h = fun x => h (x j) from
      funext fun x => kerMap_vertKer j h x]
    exact e.trans (mul_le_mul_of_nonneg_right hb (l2sq_nonneg _))
  · have hd : ¬S.val ⊆ O := ha
    obtain ⟨j,hj,hO⟩ := not_subset.mp hd
    have e := hidden_feature_star (by omega) hp3 μ h0 h1 hinv O S.val j hj hO (Frame.pivot hp hW hne j) h hh
    let c := (rp p)⁻¹
    have hc : 0 < c := inv_pos.mpr (by dsimp [rp]; positivity)
    have hker : kerMap (StarMatrix.featKer Frame.pairs (.inr S)) h = fun x => (c:ℂ)*kerMap (starKer S.val) h x := by
      funext x
      exact kerMap_const_mul _ _ _ _
    rw [hker]
    simp only [cond_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow]
    have hs : ∑ x, μ x*(c^2*‖condE μ O (kerMap (starKer S.val) h) x‖^2) =
        c^2*∑ x, μ x*‖condE μ O (kerMap (starKer S.val) h) x‖^2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    change ∑ x, μ x*(c^2*_) ≤ _
    rw [hs]
    apply (mul_le_mul_of_nonneg_left e (sq_nonneg c)).trans
    have hcancel : c^2*(p:ℝ)⁻¹=1 := by
      dsimp only [c]
      rw [inv_pow,rp_sq,inv_inv,mul_inv_cancel₀ hp0.ne']
    calc _ = (p:ℝ)⁻¹*(17-1)/(1-(p:ℝ)⁻¹)*l2sq h := by
               calc _ = (c^2*(p:ℝ)⁻¹)*((p:ℝ)⁻¹*(17-1)/(1-(p:ℝ)⁻¹))*l2sq h := by ring
                    _ = _ := by rw [hcancel,one_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right hb (l2sq_nonneg _)

theorem hidden_adjoint (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (O : Finset Site) (g : (Site → ZMod p) → ℂ)
    (hg : Observable O g) (a : Frame.Index) (ha : ¬Visible O a) :
    l2sq (featAdj (D.halfLaw hne).weight Frame.pairs g a) ≤
      (17/(p:ℝ))*(∑ x, (D.halfLaw hne).weight x*‖g x‖^2) := by
  let μ := (D.halfLaw hne).weight
  let h := featAdj μ Frame.pairs g a
  let Y := kerMap (StarMatrix.featKer Frame.pairs a) h
  let G := ∑ x, μ x*‖g x‖^2
  have h0 := (D.halfLaw hne).nonneg
  have hh := meanC_featAdj μ Frame.pairs g a
  have he := hidden_energy hp hp3 hW hne O a ha h hh
  have hj := featKer_adjoint μ Frame.pairs g a h hh
  change ∑ x, (μ x:ℂ)*(conj (Y x)*g x) = ip h h at hj
  rw [observable_pairing μ h0 O g Y hg,←l2sq_eq_re_ip] at hj
  have hcs := Overlap.fiber_cs univ μ h0 (condE μ O Y) g
  rw [hj,Complex.norm_real,Real.norm_of_nonneg (l2sq_nonneg h)] at hcs
  have hG : 0 ≤ G := sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hk := hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))
  have h2 := pow_le_pow_left₀ (l2sq_nonneg h) hk 2
  change l2sq h^2 ≤ (√((17/(p:ℝ))*l2sq h)*√G)^2 at h2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by positivity) (l2sq_nonneg h)),Real.sq_sqrt hG] at h2
  change l2sq h ≤ _*G
  rcases (l2sq_nonneg h).eq_or_lt with h1|h1
  · rw [←h1]; positivity
  · exact (le_of_mul_le_mul_left (a:=l2sq h) (by nlinarith only [h2]) h1)

end Sarkozy.RecordInduction.UpperPrime.EL.Observed
