module

public import Supplement.SelectedMiddleCoherentLiteralDiagonal

/-! A common-diagonal exception on each of two tensor arms has a crossed
contraction of order 1/p. The signed errors on either arm need only a
standard operator norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def crossForm (α : FiniteLaw X) (β : FiniteLaw Y) (U : X→Triple (ZMod p)→ℝ) (V : Y→Triple (ZMod p)→ℝ)
    (f : X→ℝ) (g : Y→ℝ) := ip (tripleLaw (fieldLaw p)) (recAdj α U f) (fun q => recAdj β V g (flip q))

/-- Quantitative decomposition into a literal auxiliary diagonal and a norm error. -/
structure DiagonalApprox (α : FiniteLaw X) (U : X→Triple (ZMod p)→ℝ) (a d : ℝ) where
  outer : X→ZMod p→ℝ
  multiplier : ZMod p→ZMod p→ℝ
  abs_multiplier : ∀ z t, |multiplier z t| ≤ 1
  outer_norm : ∀ g,nrm α (recOp (fieldLaw p) outer g) ≤ a*nrm (fieldLaw p) g
  error_norm : ∀ g,nrm α (recOp (tripleLaw (fieldLaw p)) (fun x q => U x q-diagKernel outer multiplier x q) g) ≤ d*nrm (tripleLaw (fieldLaw p)) g

theorem cross_bound (α : FiniteLaw X) (β : FiniteLaw Y) (U : X→Triple (ZMod p)→ℝ) (V : Y→Triple (ZMod p)→ℝ)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hU : ∀ F,nrm α (recOp (tripleLaw (fieldLaw p)) U F) ≤ a*nrm (tripleLaw (fieldLaw p)) F)
    (hV : ∀ F,nrm β (recOp (tripleLaw (fieldLaw p)) V F) ≤ b*nrm (tripleLaw (fieldLaw p)) F) (f : X→ℝ) (g : Y→ℝ) :
    |crossForm α β U V f g| ≤ (a*b)*nrm α f*nrm β g := by
  apply (abs_ip_le _ _ _).trans
  rw [flip_norm]
  apply (mul_le_mul (nrm_recAdj_le _ _ _ ha hU f) (nrm_recAdj_le _ _ _ hb hV g) (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _))).trans_eq
  ring

theorem cross_diag (α : FiniteLaw X) (β : FiniteLaw Y) (u : X→ZMod p→ℝ) (v : Y→ZMod p→ℝ)
    (l r : ZMod p→ZMod p→ℝ) (hl : ∀ z t, |l z t| ≤ 1) (hr : ∀ z t, |r z t| ≤ 1)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hU : ∀ F,nrm α (recOp (fieldLaw p) u F)≤a*nrm (fieldLaw p) F)
    (hV : ∀ F,nrm β (recOp (fieldLaw p) v F)≤b*nrm (fieldLaw p) F) (f : X→ℝ) (g : Y→ℝ) :
    |crossForm α β (diagKernel u l) (diagKernel v r) f g| ≤ ((p:ℝ)⁻¹*a*b)*nrm α f*nrm β g := by
  let π := fieldLaw p
  rw [crossForm,diag_cross,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  have h1 := nrm_mul_le π (fun z => l z z) (recAdj α u f) zero_le_one (fun z => hl z z)
  have h2 := nrm_mul_le π (fun z => r z z) (recAdj β v g) zero_le_one (fun z => hr z z)
  rw [one_mul] at h1 h2
  apply (mul_le_mul_of_nonneg_left (abs_ip_le π (fun z => l z z*recAdj α u f z) (fun z => r z z*recAdj β v g z)) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans (nrm_recAdj_le _ _ _ ha hU f)) (h2.trans (nrm_recAdj_le _ _ _ hb hV g))
    (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _))) (by positivity)).trans_eq
  ring

theorem crossed_approx (α : FiniteLaw X) (β : FiniteLaw Y) (U : X→Triple (ZMod p)→ℝ) (V : Y→Triple (ZMod p)→ℝ)
    {a b d e : ℝ} (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (he : 0≤e)
    (L : DiagonalApprox α U a d) (R : DiagonalApprox β V b e) (f : X→ℝ) (g : Y→ℝ) :
    |crossForm α β U V f g| ≤ ((p:ℝ)⁻¹*a*b+d*b+a*e+d*e)*nrm α f*nrm β g := by
  let C := diagKernel L.outer L.multiplier
  let D := diagKernel R.outer R.multiplier
  let P := fun x q => U x q-C x q
  let Q := fun y q => V y q-D y q
  have eq : crossForm α β U V f g = crossForm α β C D f g+crossForm α β P D f g+
      crossForm α β C Q f g+crossForm α β P Q f g := by
    simp only [crossForm,ip,recAdj,P,Q,sub_mul,mul_sub,FiniteLaw.expect_sub]; ring
  have hc := diag_norm α L.outer L.multiplier L.abs_multiplier ha L.outer_norm
  have hd' := diag_norm β R.outer R.multiplier R.abs_multiplier hb R.outer_norm
  rw [eq]
  apply ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
  apply (add_le_add (add_le_add (add_le_add (cross_diag α β _ _ _ _ L.abs_multiplier R.abs_multiplier ha hb L.outer_norm R.outer_norm f g)
    (cross_bound α β P D hd hb L.error_norm hd' f g)) (cross_bound α β C Q ha he hc R.error_norm f g))
    (cross_bound α β P Q hd he L.error_norm R.error_norm f g)).trans_eq
  ring

omit [Fintype Y] in
noncomputable def DiagonalApprox.ofSmall (α : FiniteLaw X) (U : X→Triple (ZMod p)→ℝ) {a d : ℝ} (ha : 0≤a)
    (h : ∀ g,nrm α (recOp (tripleLaw (fieldLaw p)) U g)≤d*nrm (tripleLaw (fieldLaw p)) g) : DiagonalApprox α U a d where
  outer := fun _ _ => 0
  multiplier := fun _ _ => 0
  abs_multiplier := by intro z t; norm_num
  outer_norm := by
    intro g
    have e : nrm α (recOp (fieldLaw p) (fun _ _ => 0) g)=0 := by simp [recOp,nrm,ip]
    rw [e]; exact mul_nonneg ha (nrm_nonneg _ _)
  error_norm g := by simpa only [diagKernel,zero_mul,mul_zero,sub_zero] using h g

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
