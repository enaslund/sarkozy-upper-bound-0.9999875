module

public import Supplement.SelectedMiddleCoherentArmException
public import Supplement.SelectedMiddleCoherentRawE

/-! A singleton marking a coordinate already used by the singleton
aggregate has one large term: evaluation at that same coordinate.
Every other coordinate exposes a free Paley leaf. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.JointRows.StarOps (expect_finset_sum)
variable {p : ℕ} [Fact p.Prime]

noncomputable def atPoint (a z : ZMod p) : ℝ := if a=z then p else 0
theorem atPoint_action (a : ZMod p) (F : ZMod p→ℝ) : (fieldLaw p).expect (fun z => atPoint a z*F z)=F a := by
  simp only [atPoint,ite_mul,zero_mul,field_indicator]
  field_simp [show (p:ℝ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero]

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]

noncomputable def aggregate (l : Y→I→ZMod p) (v : ℝ) (y : Y) (z : ZMod p) := v*∑ i,centeredPointKernel (l y i) z
noncomputable def marked (l : Y→I→ZMod p) (j : I) (y : Y) (z : ZMod p) := Sarkozy.SpectralC.chiRe (z-l y j)

omit [DecidableEq I] [Fintype Y] in
theorem marked_eval (l : Y→I→ZMod p) (v : ℝ) (j : I) (G : ZMod p×ZMod p→ℝ) (y : Y) :
    twoMap (marked l j) (aggregate l v) G y =
      v*((∑ i,evalStar {j} i G (l y))-(Fintype.card I:ℝ)*recOp (fieldLaw p) (marked l j) (meanRight (fieldLaw p) G) y) := by
  let π := fieldLaw p
  have e (z : ZMod p) : π.expect (fun t => (marked l j y z*aggregate l v y t)*G (z,t))=
      v*(∑ i,marked l j y z*(G (z,l y i)-meanRight π G z)) := by
    have h (t : ZMod p) : (marked l j y z*aggregate l v y t)*G (z,t)=
        v*∑ i,marked l j y z*(centeredPointKernel (l y i) t*G (z,t)) := by simp only [aggregate,←mul_sum,←sum_mul]; ring
    simp only [h,FiniteLaw.expect_const_mul,expect_finset_sum,centeredPoint_action,π,meanRight]
  rw [twoMap,recOp,FiniteLaw.expect_product]
  change π.expect (fun z => π.expect (fun t => (marked l j y z*aggregate l v y t)*G (z,t)))=_
  simp only [e,mul_sub,FiniteLaw.expect_const_mul,expect_finset_sum,FiniteLaw.expect_sub,sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [evalStar,Sarkozy.SpectralD.StarMatrix.psi,prod_singleton,recOp,marked,meanRight,π,card_univ]

omit [Fintype I] [DecidableEq I] [Fintype Y] in
theorem matched_action (l : Y→I→ZMod p) (v : ℝ) (j : I) (G : ZMod p×ZMod p→ℝ) (y : Y) :
    kernelSlice (fun x t => v*atPoint (l x j) t) (fun z t => Sarkozy.SpectralC.chiRe (z-t)) G y =
      v*evalStar {j} j G (l y) := by
  simp only [kernelSlice,recOp,mul_assoc,FiniteLaw.expect_const_mul,atPoint_action,evalStar,Sarkozy.SpectralD.StarMatrix.psi,prod_singleton]

noncomputable def markedApprox (β : FiniteLaw Y) (l : Y→I→ZMod p) (v : ℝ) (j : I)
    {u a : ℝ} (hu : 0≤u) (ha : 0≤a) (hcoord : ∀ g,nrm β (fun y => g (l y j))≤nrm (fieldLaw p) g)
    (hfree : ∀ (i : I), i≠j → ∀ G,nrm β (fun y => evalStar {j} i G (l y)) ≤ u*nrm ((fieldLaw p).product (fieldLaw p)) G)
    (hraw : ∀ F,nrm β (recOp (fieldLaw p) (marked l j) F) ≤ a*nrm (fieldLaw p) F) :
    SliceApprox β (marked l j) (aggregate l v) |v| (|v| *((Fintype.card I:ℝ)*u+(Fintype.card I:ℝ)*a)) := by
  let π := fieldLaw p
  refine ⟨fun x t => v*atPoint (l x j) t,fun z t => Sarkozy.SpectralC.chiRe (z-t),fun z t => abs_chi_le_one (z-t),?_,?_⟩
  · intro g
    have e (y : Y) : recOp π (fun x t => v*atPoint (l x j) t) g y=v*g (l y j) := by simp only [recOp,mul_assoc,FiniteLaw.expect_const_mul,π,atPoint_action]
    rw [funext e,nrm_smul]; exact mul_le_mul_of_nonneg_left (hcoord g) (abs_nonneg _)
  · intro G
    let M := meanRight π G
    let A := fun i y => evalStar {j} i G (l y)
    have m : nrm π M ≤ nrm (π.product π) G := by
      apply le_of_sq_le_sq _ (nrm_nonneg _ _)
      rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product]
      exact π.expect_mono (fun z => π.mean_sq_le_second_moment _)
    have e (y : Y) : twoMap (marked l j) (aggregate l v) G y-
        kernelSlice (fun x t => v*atPoint (l x j) t) (fun z t => Sarkozy.SpectralC.chiRe (z-t)) G y=
        v*((∑ i∈univ.erase j,A i y)-(Fintype.card I:ℝ)*recOp π (marked l j) M y) := by
      rw [marked_eval,matched_action]
      change v*((∑ i,A i y)-_)-v*A j y=_
      rw [←sum_erase_add univ (fun i => A i y) (mem_univ j)]; ring
    rw [funext e,nrm_smul]
    apply (mul_le_mul_of_nonneg_left (nrm_sub_le _ _ _) (abs_nonneg _)).trans
    rw [nrm_smul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]
    have su := (nrm_sum_le β (univ.erase j) A).trans (sum_le_sum (fun i hi => hfree i (ne_of_mem_erase hi) G))
    rw [sum_const,nsmul_eq_mul] at su
    have card : ((univ.erase j).card:ℝ)≤Fintype.card I := by exact_mod_cast card_le_univ (univ.erase j)
    have LL := su.trans (mul_le_mul_of_nonneg_right card (mul_nonneg hu (nrm_nonneg _ _)))
    have RR := (hraw M).trans (mul_le_mul_of_nonneg_left m ha)
    apply (mul_le_mul_of_nonneg_left (add_le_add LL (mul_le_mul_of_nonneg_left RR (Nat.cast_nonneg _))) (abs_nonneg _)).trans_eq
    ring

noncomputable def SliceApprox.mono {β : FiniteLaw Y} {v P : Y→ZMod p→ℝ} {b e B E : ℝ} (R : SliceApprox β v P b e)
    (hb : b≤B) (he : e≤E) : SliceApprox β v P B E :=
  ⟨R.outer,R.multiplier,R.abs_multiplier,fun F => (R.outer_norm F).trans (mul_le_mul_of_nonneg_right hb (nrm_nonneg _ _)),
    fun G => (R.error_norm G).trans (mul_le_mul_of_nonneg_right he (nrm_nonneg _ _))⟩

noncomputable def SliceApprox.pure (β : FiniteLaw Y) (P : Y→ZMod p→ℝ) {a : ℝ}
    (hP : ∀ g,nrm β (recOp (fieldLaw p) P g)≤a*nrm (fieldLaw p) g) : SliceApprox β (fun _ _ => 1) P a 0 := by
  refine ⟨P,fun _ _ => 1,by intro z t; norm_num,hP,?_⟩
  intro G
  have e (y : Y) : twoMap (fun _ _ => 1) P G y = kernelSlice P (fun _ _ => 1) G y := by
    simp only [twoMap,kernelSlice,recOp,one_mul,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul]
    exact expect_comm _ _ _
  simp only [e,sub_self,zero_mul,nrm,ip,FiniteLaw.expect_const,Real.sqrt_zero,le_rfl]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
