module

public import Supplement.SelectedMiddleCoherentCrossedForms

/-! Propagate a constant literal-diagonal exception on the core arm through
the opposite, private feature, preserving the shared trace coordinate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def twoMap (v P : Y→ZMod p→ℝ) (G : ZMod p×ZMod p→ℝ) (y : Y) :=
  recOp ((fieldLaw p).product (fieldLaw p)) (fun y q => v y q.1*P y q.2) G y

noncomputable def kernelSlice (outer : Y→ZMod p→ℝ) (m : ZMod p→ZMod p→ℝ)
    (G : ZMod p×ZMod p→ℝ) (y : Y) := recOp (fieldLaw p) outer (fun t => (fieldLaw p).expect (fun z => m z t*G (z,t))) y

structure SliceApprox (β : FiniteLaw Y) (v P : Y→ZMod p→ℝ) (b e : ℝ) where
  outer : Y→ZMod p→ℝ
  multiplier : ZMod p→ZMod p→ℝ
  abs_multiplier : ∀ z t, |multiplier z t| ≤ 1
  outer_norm : ∀ F,nrm β (recOp (fieldLaw p) outer F) ≤ b*nrm (fieldLaw p) F
  error_norm : ∀ G,nrm β (fun y => twoMap v P G y-kernelSlice outer multiplier G y) ≤ e*nrm ((fieldLaw p).product (fieldLaw p)) G

theorem diagonal_mean (F : ZMod p×ZMod p→ℝ) :
    ((fieldLaw p).product (fieldLaw p)).expect (fun q => diagWeight q.1 q.2*F q)=literalMean F := by
  rw [FiniteLaw.expect_product]; simp_rw [weight_expect]; exact FiniteLaw.expect_const_mul _ _ _

omit [Fintype X] [Fintype Y] in
theorem arm_diagonal (c : ℝ) (v P : Y→ZMod p→ℝ) (F : Triple (ZMod p)→ℝ) (x : X×Y) :
    recOp (tripleLaw (fieldLaw p)) (withArm (fun _ q => c*diagWeight q.1 q.2) v P) F x =
      c*twoMap v P (diagonalSlice F) x.2 := by
  let π := fieldLaw p
  simp only [recOp,twoMap,withArm,tripleLaw,FiniteLaw.expect_product,diagonalSlice,←FiniteLaw.expect_const_mul]
  apply π.expect_congr; intro z; rw [expect_comm π π]
  apply π.expect_congr; intro t
  have e (s : ZMod p) : ((c*diagWeight z s)*(v x.2 z*P x.2 t))*F (z,s,t)=diagWeight z s*(c*(v x.2 z*P x.2 t)*F (z,s,t)) := by ring
  simp_rw [e]; rw [weight_expect]; ring

theorem second_norm (α : FiniteLaw X) (β : FiniteLaw Y) (h : Y→ℝ) : nrm (α.product β) (fun x => h x.2)=nrm β h := by
  unfold nrm ip; rw [FiniteLaw.expect_product]; simp only [FiniteLaw.expect_const]

noncomputable def arm_approx (α : FiniteLaw X) (β : FiniteLaw Y) (A : X→ZMod p×ZMod p→ℝ)
    (v P : Y→ZMod p→ℝ) {a d b e c : ℝ} (ha : 0≤a) (hd : 0≤d) (he : 0≤e)
    (hA : ∀ F,nrm α (fun x => recOp ((fieldLaw p).product (fieldLaw p)) A F x-c*literalMean F) ≤ d*nrm ((fieldLaw p).product (fieldLaw p)) F)
    (hv : ∀ y z, |v y z| ≤ 1) (hP : ∀ F,nrm β (recOp (fieldLaw p) P F) ≤ a*nrm (fieldLaw p) F)
    (R : SliceApprox β v P b e) : DiagonalApprox (α.product β) (withArm A v P) (|c| * b) (d*a+|c| * e) := by
  let π := fieldLaw p
  let ν := α.product β
  let γ := tripleLaw π
  let E := fun (x : X) (q : ZMod p×ZMod p) => A x q-c*diagWeight q.1 q.2
  let outer := fun (x : X×Y) t => c*R.outer x.2 t
  refine ⟨outer,R.multiplier,R.abs_multiplier,?_,?_⟩
  · intro F
    have e (x : X×Y) : recOp π outer F x=c*recOp π R.outer F x.2 := by simp only [recOp,outer,mul_assoc,FiniteLaw.expect_const_mul]
    rw [funext e,nrm_smul,second_norm]
    exact (mul_le_mul_of_nonneg_left (R.outer_norm F) (abs_nonneg _)).trans_eq (by ring)
  · intro F
    have eA (G : ZMod p×ZMod p→ℝ) (x : X) : recOp (π.product π) E G x=recOp (π.product π) A G x-c*literalMean G := by
      simp only [E,recOp,sub_mul,FiniteLaw.expect_sub,mul_assoc,FiniteLaw.expect_const_mul,π,diagonal_mean]
    have A' (G : ZMod p×ZMod p→ℝ) : nrm α (recOp (π.product π) E G)≤d*nrm (π.product π) G := by
      rw [funext (eA G)]; exact hA G
    have EQ (x : X×Y) : recOp γ (fun y q => withArm A v P y q-diagKernel outer R.multiplier y q) F x =
        recOp γ (withArm E v P) F x+
        c*(twoMap v P (diagonalSlice F) x.2-kernelSlice R.outer R.multiplier (diagonalSlice F) x.2) := by
      have diagonal_eq := arm_diagonal (p:=p) c v P F x
      have de : recOp γ (diagKernel outer R.multiplier) F x = c*kernelSlice R.outer R.multiplier (diagonalSlice F) x.2 := by
        rw [diag_action]; simp only [outer,kernelSlice,recOp,mul_assoc,FiniteLaw.expect_const_mul]
      have diff : recOp γ (fun y q => withArm A v P y q-diagKernel outer R.multiplier y q) F x =
          recOp γ (withArm A v P) F x-recOp γ (diagKernel outer R.multiplier) F x := by simp only [recOp,sub_mul,FiniteLaw.expect_sub]
      rw [diff,de,mul_sub,←diagonal_eq]
      have e : recOp γ (withArm E v P) F x=recOp γ (withArm A v P) F x-
          recOp γ (withArm (fun _ q => c*diagWeight q.1 q.2) v P) F x := by simp only [recOp,withArm,E,sub_mul,FiniteLaw.expect_sub]
      rw [e]; ring
    rw [funext EQ]
    apply (nrm_add_le _ _ _).trans
    rw [nrm_smul,second_norm α β (fun y => twoMap v P (diagonalSlice F) y-kernelSlice R.outer R.multiplier (diagonalSlice F) y)]
    have bound := withArm_norm α β π E v P hv hd ha A' hP F
    have other := (R.error_norm _).trans (mul_le_mul_of_nonneg_left (diagonalSlice_norm F) he)
    exact (add_le_add bound (mul_le_mul_of_nonneg_left other (abs_nonneg _))).trans_eq (by ring)

noncomputable def DiagonalApprox.mono {α : FiniteLaw X} {U : X→Triple (ZMod p)→ℝ} {a d A D : ℝ}
    (h : DiagonalApprox α U a d) (ha : a≤A) (hd : d≤D) : DiagonalApprox α U A D :=
  ⟨h.outer,h.multiplier,h.abs_multiplier,fun g => (h.outer_norm g).trans (mul_le_mul_of_nonneg_right ha (nrm_nonneg _ _)),
    fun g => (h.error_norm g).trans (mul_le_mul_of_nonneg_right hd (nrm_nonneg _ _))⟩

noncomputable def DiagonalApprox.prodComm (α : FiniteLaw X) (β : FiniteLaw Y) (U : Y×X→Triple (ZMod p)→ℝ)
    {a d : ℝ} (h : DiagonalApprox (β.product α) U a d) : DiagonalApprox (α.product β) (fun x => U (x.2,x.1)) a d := by
  refine ⟨fun x => h.outer (x.2,x.1),h.multiplier,h.abs_multiplier,?_,?_⟩
  · intro g; change nrm (α.product β) (fun x => recOp _ h.outer g (x.2,x.1)) ≤ _; rw [nrm_prodComm]; exact h.outer_norm g
  · intro g; change nrm (α.product β) (fun x => recOp _ (fun y q => U y q-diagKernel h.outer h.multiplier y q) g (x.2,x.1)) ≤ _; rw [nrm_prodComm]; exact h.error_norm g

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
