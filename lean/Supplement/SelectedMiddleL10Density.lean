module

public import Supplement.SelectedMiddleL10Triangles
public import Supplement.MiddleRootGates
public import Sarkozy.MiddleCertificates.Route

/-! Quantitative control of the constant vector for the L10 chamber
operator from directed-triangle counts and the three graded extension steps. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10
open Finset Sarkozy.Labellings Sarkozy.MiddleCertificates Sarkozy.MiddlePrimeInputs Sarkozy.Cuts Sarkozy.PartV
open scoped InnerProductSpace

private noncomputable abbrev D := withOrder MidCut.l10 (ordMid .l10)

private theorem step_prices {p : ℕ} (hp : 100 ≤ p) :
    (∏ j, stepLower (p:ℝ) 6 (D.tdeg j)) = ((p:ℝ)-25)^2 * (p-12)/32 ∧
    (∏ j, stepUpper (p:ℝ) (D.tdeg j)) = ((p:ℝ)+1)^2 * p/32 := by
  rw [prod_tdeg_ordMid,prod_tdeg_ordMid]
  have hp' : (100:ℝ) ≤ p := by exact_mod_cast hp
  norm_num [stepLower,stepUpper,softError,gradedA,gradedB,tList]
  constructor
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · ring

noncomputable abbrev density {p : ℕ} [Fact p.Prime] (hne : (injLabellings (ZMod p) cut.G).Nonempty) :=
  rowFun (cut.halfLaw hne) (fun x y => cut.cutK x y / cut.cutZ hne)

theorem density_bounds {p : ℕ} [Fact p.Prime] (hp : 128 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) {x : Half → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) cut.halfGraph) :
    1-64/(p:ℝ) ≤ density hne x ∧ density hne x ≤ 1+11/(p:ℝ) := by
  obtain ⟨hl,hu⟩ := step_prices (show 100 ≤ p by omega)
  have hpR : (128:ℝ) ≤ p := by exact_mod_cast hp
  have hpf : (0:ℝ) < p := by linarith
  have hlo : (0:ℝ) < ((p:ℝ)-25)^2 * (p-12)/32 := by positivity [(show (25:ℝ)<p by linarith),(show (12:ℝ)<p by linarith)]
  have hup : 0 < ((p:ℝ)+1)^2 * p /32 := by positivity
  have hlp : 0 < ∏ j, stepLower (Fintype.card (ZMod p)) 6 (D.tdeg j) := by rwa [ZMod.card,hl]
  have hr := (D.rho_bounds w (by decide +kernel : Fintype.card MidCut.l10.Vertex ≤ 6) hne hlp hx).1
  have hn := (D.Ncount_bounds w (by decide +kernel : Fintype.card MidCut.l10.Vertex ≤ 6) hx).2
  rw [ZMod.card,hu] at hn
  rw [ZMod.card,hl,hu] at hr
  have hHpos : (0:ℝ) ≤ (injLabellings (ZMod p) cut.halfGraph).card := Nat.cast_nonneg _
  have hFpos : (0:ℝ) < (injLabellings (ZMod p) cut.G).card := Nat.cast_pos.mpr (card_pos.mpr hne)
  obtain ⟨hH,hF⟩ := Triangles.physical_counts (show 9 ≤ p by omega) h3
  constructor
  · refine le_trans ?_ hr
    rw [le_div_iff₀ hup]
    field_simp
    nlinarith only [hpR]
  · rw [density,cut.rho_eq,div_le_iff₀ hFpos]
    change (D.Ncount x : ℝ) * _ ≤ _
    have hnum := mul_le_mul hn hH hHpos hup.le
    have hden := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+11/(p:ℝ))
    refine hnum.trans (le_trans ?_ hden)
    field_simp
    have ha : 0 ≤ (p:ℝ)-1 := by linarith
    have hb : 0 ≤ (p:ℝ)^2 - 101*p + 99 := by nlinarith [mul_nonneg hpf.le (show 0 ≤ (p:ℝ)-128 by linarith)]
    nlinarith only [mul_nonneg (sq_nonneg ((p:ℝ)+1)) (mul_nonneg ha hb)]

private theorem apply_one {p : ℕ} [Fact p.Prime] (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    Spectral.cutOp cut hne (Spectral.cutOne cut hne) = InfluenceGlue.l2Map (cut.halfLaw hne) (density hne) := by
  let μ := cut.halfLaw hne
  ext x
  simp only [Spectral.cutOp,Spectral.cutOne,Spectral.kernelOp_ofLp,InfluenceGlue.l2Map_ofLp,
    density,rowFun,FiniteLaw.expect,mul_one,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  have h := Real.mul_self_sqrt (μ.nonneg y)
  change _ = _ * (μ.weight y * _)
  change _ = √(μ.weight x) * (μ.weight y * (cut.cutK x y / cut.cutZ hne))
  linear_combination (√(μ.weight x) * (cut.cutK x y / cut.cutZ hne)) * h

theorem density_mean {p : ℕ} [Fact p.Prime] (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    (cut.halfLaw hne).expect (density hne) = 1 := by
  have h := Spectral.cutOp_mean cut hne
  rw [apply_one,Spectral.cutOne,InfluenceGlue.inner_l2Map] at h
  simpa only [one_mul] using h

/-- The two asymmetric pointwise bounds and the exact mean give
a smaller variance than squaring the larger pointwise error. -/
theorem density_variance {p : ℕ} [Fact p.Prime] (hp : 128 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    (cut.halfLaw hne).expect (fun x => (density hne x-1)^2) ≤ 704/(p:ℝ)^2 := by
  let A : ℝ := 64/(p:ℝ)
  let B : ℝ := 11/(p:ℝ)
  let u := fun x => density hne x-1
  have hm : (cut.halfLaw hne).expect u = 0 := by rw [show u = _ from rfl,FiniteLaw.expect_sub,density_mean,FiniteLaw.expect_const,sub_self]
  calc
    _ ≤ (cut.halfLaw hne).expect (fun x => (B-A)*u x + A*B) := by
      refine Peyre.expect_mono_ae _ fun x hx => ?_
      obtain ⟨hlo,hhi⟩ := density_bounds hp h3 w hne ((graphLaw_weight_ne_zero _ _ _).mp hx)
      change _ ≤ (B-A)*(density hne x-1) + A*B
      change 1-A ≤ _ at hlo
      change _ ≤ 1+B at hhi
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    _ = _ := by rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,hm,FiniteLaw.expect_const,mul_zero,zero_add]; dsimp [A,B]; ring

/-- On the true half law, the norm of the constant-vector coupling is
at most 27/p; its squared norm is at most 704/p². -/
theorem constant_coupling {p : ℕ} [Fact p.Prime] (hp : 128 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    ‖Spectral.cutOp cut hne (Spectral.cutOne cut hne) - Spectral.cutOne cut hne‖ ≤ 27/(p:ℝ) := by
  rw [apply_one,Spectral.cutOne,← map_sub]
  let f := fun x => density hne x-1
  change ‖InfluenceGlue.l2Map (cut.halfLaw hne) f‖ ≤ _
  have h := density_variance hp h3 w hne
  rw [← InfluenceGlue.norm_l2Map_sq (cut.halfLaw hne) f] at h
  have hr : 704/(p:ℝ)^2 ≤ (27/(p:ℝ))^2 := by rw [div_pow]; gcongr; norm_num
  exact le_of_sq_le_sq (h.trans hr) (by positivity)

/-- At every selected row the published positive allowance pays for the
constant coupling when the centered compression is at most a tenth. -/
theorem positive_gate (i : Fin 33) {p : ℕ} (hp : pieceStart i ≤ p) :
    (27/(p:ℝ))^2 / (1-1/10) ≤ ((params i .one).B:ℝ)/p := by
  have htab : ∀ j : Fin 33, (810:ℚ) ≤ (params j .one).B * pieceStart j := by decide +kernel
  have hB : 0 ≤ ((params i .one).B:ℝ) := (inflation i .one).2.1
  have hP : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := pieceStart_ge i; omega)
  have hT : (810:ℝ) ≤ ((params i .one).B:ℝ)*pieceStart i := by exact_mod_cast htab i
  have h := hT.trans (mul_le_mul_of_nonneg_left (show (pieceStart i:ℝ) ≤ p by exact_mod_cast hp) hB)
  field_simp
  linarith

theorem positive_of_centered (i : Fin 33) {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p)
    (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hcomp : ∀ (hne : (injLabellings (ZMod p) cut.G).Nonempty)
      (f : EuclideanSpace ℝ (Half → ZMod p)), ⟪Spectral.cutOne cut hne,f⟫_ℝ = 0 →
      |⟪f,Spectral.cutOp cut hne f⟫_ℝ| ≤ (1/10) * ‖f‖^2) :
    MiddleCertificates.CutUpper (p:=p) cut (params i .one).B :=
  MiddleCertificates.cutUpper_of_compression cut (by norm_num) (positive_gate i hp)
    (constant_coupling (by have := pieceStart_ge i; omega) h3 w) hcomp

end Sarkozy.RecordInduction.MiddleRoot.L10
