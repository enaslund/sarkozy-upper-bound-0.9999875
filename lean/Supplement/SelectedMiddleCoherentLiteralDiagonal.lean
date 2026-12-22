module

public import Supplement.SelectedMiddleCoherentTriple

/-! A literal auxiliary-field diagonal has unit Hilbert-space normalization.
Two such diagonals on crossed arms overlap only when all three fields agree,
which saves exactly 1/p in the bilinear contraction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
variable {p : ℕ} [Fact p.Prime]

noncomputable def diagWeight (z s : ZMod p) : ℝ := if z=s then Real.sqrt p else 0
noncomputable def diagonalSlice (F : Triple (ZMod p)→ℝ) (q : ZMod p×ZMod p) := rad p*F (q.1,q.1,q.2)

theorem field_indicator (z : ZMod p) (g : ZMod p→ℝ) :
    (fieldLaw p).expect (fun s => if z=s then g s else 0)=(p:ℝ)⁻¹*g z := by
  rw [fieldLaw,uniform_diagonal_expect,ZMod.card]; ring

theorem weight_expect (z : ZMod p) (g : ZMod p→ℝ) :
    (fieldLaw p).expect (fun s => diagWeight z s*g s)=rad p*g z := by
  simp only [diagWeight,ite_mul,zero_mul,field_indicator]
  rw [rad_sq]; linear_combination rad p*g z*rad_sqrt (p:=p)

theorem diagonalSlice_norm (F : Triple (ZMod p)→ℝ) :
    nrm ((fieldLaw p).product (fieldLaw p)) (diagonalSlice F) ≤ nrm (tripleLaw (fieldLaw p)) F := by
  let π := fieldLaw p
  apply le_of_sq_le_sq _ (nrm_nonneg _ _)
  simp only [nrm_sq_expect,tripleLaw,FiniteLaw.expect_product,diagonalSlice,mul_pow,←rad_sq]
  apply π.expect_mono; intro z
  rw [expect_comm π π (fun s t => F (z,s,t)^2)]
  apply π.expect_mono; intro t
  rw [←field_indicator z (fun s => F (z,s,t)^2)]
  apply π.expect_mono; intro s; split <;> simp only [le_rfl,sq_nonneg]

noncomputable def diagKernel {X : Type*} (w : X→ZMod p→ℝ) (m : ZMod p→ZMod p→ℝ)
    (x : X) (q : Triple (ZMod p)) := diagWeight q.1 q.2.1*(m q.1 q.2.2*w x q.2.2)

theorem diag_action {X : Type*} (w : X→ZMod p→ℝ) (m : ZMod p→ZMod p→ℝ)
    (F : Triple (ZMod p)→ℝ) (x : X) :
    recOp (tripleLaw (fieldLaw p)) (diagKernel w m) F x =
      recOp (fieldLaw p) w (fun t => (fieldLaw p).expect (fun z => m z t*diagonalSlice F (z,t))) x := by
  let π := fieldLaw p
  simp only [recOp,tripleLaw,FiniteLaw.expect_product,diagKernel,diagonalSlice]
  rw [show (fieldLaw p).expect (fun t => w x t*(fieldLaw p).expect (fun z => m z t*(rad p*F (z,z,t))))=
      π.expect (fun z => π.expect (fun t => w x t*(m z t*(rad p*F (z,z,t))))) by simp_rw [←FiniteLaw.expect_const_mul]; exact expect_comm _ _ _]
  apply π.expect_congr; intro z; rw [expect_comm π π]
  apply π.expect_congr; intro t
  have e (s : ZMod p) : diagWeight z s*(m z t*w x t)*F (z,s,t)=diagWeight z s*((m z t*w x t)*F (z,s,t)) := by ring
  change (fieldLaw p).expect (fun s => (diagWeight z s*(m z t*w x t))*F (z,s,t))=_
  simp_rw [e]; rw [weight_expect]; ring

theorem diag_norm {X : Type*} [Fintype X] (α : FiniteLaw X) (w : X→ZMod p→ℝ) (m : ZMod p→ZMod p→ℝ)
    (hm : ∀ z t, |m z t|≤1) {a : ℝ} (ha : 0≤a) (hw : ∀ g,nrm α (recOp (fieldLaw p) w g)≤a*nrm (fieldLaw p) g)
    (F : Triple (ZMod p)→ℝ) :
    nrm α (recOp (tripleLaw (fieldLaw p)) (diagKernel w m) F) ≤ a*nrm (tripleLaw (fieldLaw p)) F := by
  let π := fieldLaw p
  have e := funext (diag_action w m F)
  rw [e]; apply (hw _).trans; apply mul_le_mul_of_nonneg_left _ ha
  let G := fun q : ZMod p×ZMod p => m q.1 q.2*diagonalSlice F q
  have n := nrm_mul_le (π.product π) (fun q => m q.1 q.2) (diagonalSlice F) zero_le_one (fun q => hm q.1 q.2)
  rw [one_mul] at n
  exact (meanLeft_norm π π G).trans (n.trans (diagonalSlice_norm F))

omit [Fact p.Prime] in
theorem diag_adj {X : Type*} [Fintype X] (α : FiniteLaw X) (w : X→ZMod p→ℝ) (m : ZMod p→ZMod p→ℝ)
    (f : X→ℝ) (q : Triple (ZMod p)) :
    recAdj α (diagKernel w m) f q=diagWeight q.1 q.2.1*(m q.1 q.2.2*recAdj α w f q.2.2) := by
  simp only [recAdj,diagKernel,mul_assoc,FiniteLaw.expect_const_mul]

theorem diag_cross {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (u : X→ZMod p→ℝ) (v : Y→ZMod p→ℝ) (l r : ZMod p→ZMod p→ℝ) (f : X→ℝ) (g : Y→ℝ) :
    ip (tripleLaw (fieldLaw p)) (recAdj α (diagKernel u l) f) (fun q => recAdj β (diagKernel v r) g (flip q)) =
      (p:ℝ)⁻¹*(fieldLaw p).expect (fun z => (l z z*recAdj α u f z)*(r z z*recAdj β v g z)) := by
  let π := fieldLaw p
  simp only [ip,tripleLaw,FiniteLaw.expect_product,diag_adj,flip]
  rw [←FiniteLaw.expect_const_mul]
  apply π.expect_congr; intro z
  have e (s t : ZMod p) : (diagWeight z s*(l z t*recAdj α u f t))*(diagWeight z t*(r z s*recAdj β v g s)) =
      diagWeight z s*(diagWeight z t*((l z t*recAdj α u f t)*(r z s*recAdj β v g s))) := by ring
  simp_rw [e,FiniteLaw.expect_const_mul,weight_expect]
  rw [rad_sq]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
