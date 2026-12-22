module

public import Supplement.PhysicalUpperLineDensePivot
public import Supplement.SelectedUpperELObservedAdjoint

/-! Projection to observed labels prices every hidden singleton or star
against the actual graph law. The estimate is summed on arbitrary
families of hidden features without any orthogonality requirement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.PartV
open Sarkozy.RecordInduction.UpperPrime.EL.Observed (Observable observable_pairing)
open scoped BigOperators ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Fintype U] [DecidableEq U] {s : Bool}

noncomputable def hiddenUnit (p : ℕ) :=
  (p:ℝ)⁻¹*(density (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹-1)/(1-(p:ℝ)⁻¹)

omit [Fact p.Prime] in
theorem unit_nonnegative (hp : P3≤p) : 0≤hiddenUnit p := by
  have big : (167*2^40:ℝ)≤p := by exact_mod_cast hp
  have pp : 0<(p:ℝ) := by linarith
  have q0 : 0≤(p:ℝ)⁻¹ := inv_nonneg.mpr pp.le
  have q : (p:ℝ)⁻¹ ≤ 0.0000000000000055 := by
    rw [←one_div,div_le_iff₀ pp];linarith
  have r : √((p:ℝ)⁻¹) ≤ 0.000000075 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have r0 := Real.sqrt_nonneg (p:ℝ)⁻¹
  have den : 0<1-10*√((p:ℝ)⁻¹)-295*(p:ℝ)⁻¹ := by linarith
  have d : 1≤density (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹ := (le_div_iff₀ den).mpr (by linarith)
  exact div_nonneg (mul_nonneg q0 (sub_nonneg.mpr d)) (by linarith)

private theorem cond_scale (μ : (U → ZMod p) → ℝ) (O : Finset U) (k : ℂ)
    (F : (U → ZMod p) → ℂ) (x : U → ZMod p) :
    condE μ O (fun y => k * F y) x = k * condE μ O F x := by
  unfold condE
  rw [←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

def Visible {D : Finset (Finset I)} (O : Finset I) : Feat I D → Prop
  | .inl j => j ∈ O
  | .inr S => S.val ⊆ O

variable (D : Finset (Finset I))
theorem hidden_energy (hp : P3 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (G s)).Nonempty) (O : Finset I)
    (a : Feat I D) (ha : ¬Visible O a) (h : ZMod p → ℂ) (hh : meanC h = 0) :
    ∑ x, (halfLaw hne).weight x*‖condE (halfLaw hne).weight O
      (kerMap (StarMatrix.featKer D a) h) x‖^2 ≤ (hiddenUnit p)*l2sq h := by
  let μ := (halfLaw hne).weight
  obtain ⟨h0,h1,hinv,_⟩ := graphWeight_hyps _ (chart_nonempty hne)
  have big : 10^14≤p := (by decide : 10^14≤P3).trans hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  rcases a with j|S
  · have hj : j ∉ O := ha
    have e := hidden_feature_vert (by omega) hp3 μ h0 h1 hinv O j hj (pivot_density hp hW hne j) h hh
    rw [show kerMap (StarMatrix.featKer D (.inl j)) h = fun x => h (x j) from
      funext fun x => kerMap_vertKer j h x]
    exact e
  · have hd : ¬S.val ⊆ O := ha
    obtain ⟨j,hj,hO⟩ := not_subset.mp hd
    have e := hidden_feature_star (by omega) hp3 μ h0 h1 hinv O S.val j hj hO (pivot_density hp hW hne j) h hh
    let c := (rp p)⁻¹
    have hc : 0 < c := inv_pos.mpr (by dsimp [rp]; positivity)
    have hker : kerMap (StarMatrix.featKer D (.inr S)) h = fun x => (c:ℂ)*kerMap (starKer S.val) h x := by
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
    change _ ≤ hiddenUnit p*l2sq h
    unfold hiddenUnit
    linear_combination (norm := (ring_nf; rfl)) ( (p:ℝ)⁻¹*(density (√((p:ℝ)⁻¹)) (p:ℝ)⁻¹-1)/(1-(p:ℝ)⁻¹)*l2sq h) * hcancel

theorem hidden_adjoint (hp : P3 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (G s)).Nonempty) (O : Finset I) (g : (I → ZMod p) → ℂ)
    (hg : Observable O g) (a : Feat I D) (ha : ¬Visible O a) :
    l2sq (featAdj (halfLaw hne).weight D g a) ≤
      (hiddenUnit p)*(∑ x, (halfLaw hne).weight x*‖g x‖^2) := by
  let μ := (halfLaw hne).weight
  let h := featAdj μ D g a
  let Y := kerMap (StarMatrix.featKer D a) h
  let G := ∑ x, μ x*‖g x‖^2
  have h0 := (halfLaw hne).nonneg
  have hh := meanC_featAdj μ D g a
  have he := hidden_energy D hp hp3 hW hne O a ha h hh
  have hj := featKer_adjoint μ D g a h hh
  change ∑ x, (μ x:ℂ)*(conj (Y x)*g x) = ip h h at hj
  rw [observable_pairing μ h0 O g Y hg,←l2sq_eq_re_ip] at hj
  have hcs := Overlap.fiber_cs univ μ h0 (condE μ O Y) g
  rw [hj,Complex.norm_real,Real.norm_of_nonneg (l2sq_nonneg h)] at hcs
  have hG : 0 ≤ G := sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hk := hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))
  have h2 := pow_le_pow_left₀ (l2sq_nonneg h) hk 2
  change l2sq h^2 ≤ (√((hiddenUnit p)*l2sq h)*√G)^2 at h2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (unit_nonnegative hp) (l2sq_nonneg h)),Real.sq_sqrt hG] at h2
  change l2sq h ≤ _*G
  rcases (l2sq_nonneg h).eq_or_lt with h1|h1
  · rw [←h1]; exact mul_nonneg (unit_nonnegative hp) hG
  · exact (le_of_mul_le_mul_left (a:=l2sq h) (by nlinarith only [h2]) h1)

theorem hidden_family (hp : P3≤p) (hp3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (O : Finset I) (g : (I → ZMod p) → ℂ)
    (hg : Observable O g) (H : Finset (Feat I D)) (hH : ∀ a∈H,¬Visible O a) :
    (∑ a∈H,l2sq (featAdj (halfLaw hn).weight D g a)) ≤
      H.card*hiddenUnit p*(∑ x,(halfLaw hn).weight x*‖g x‖^2) := by
  apply (sum_le_sum fun a ha => hidden_adjoint D hp hp3 w hn O g hg a (hH a ha)).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
