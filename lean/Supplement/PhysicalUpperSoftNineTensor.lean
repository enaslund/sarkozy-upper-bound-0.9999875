module

public import Supplement.PhysicalUpperSoftNinePrimeNorms
public import Supplement.PhysicalUpperStrictTensor
public import Sarkozy.NormBoundsPaper2.Sectors

/-! Tensor the physical couplings on the original full, nonuniform half
marginals. A singleton sector uses the published signed one-prime price,
and larger sectors use the two independently bounded centered norms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Matrix Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Extraction Sarkozy.Labellings Sarkozy.SpectralC
open Sarkozy.IndexSupport Sarkozy.SignedGram Sarkozy.UpperComparison Sarkozy.F7Repair
open Sarkozy.NormBoundsPaper2 (chg chg1 change_le)
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem original_symmetric (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty) (h3 : p%4=3) (f g : HalfSpace p k → ℝ) :
    form (originalPair hn₂) g f=form (originalPair hn₂) f g := by
  rw [←chart_pull,←chart_pull,original_chart hn hn₂ h3,original_chart hn hn₂ h3]
  let K := rawNorm hn (old k)
  let μ := halfLaw hn
  have e : (fun y x => K x y)=K := by
    funext y x
    change channelH (old k) x y/_=channelH (old k) y x/_
    rw [old_kernel_swap h3]
  exact (kernelForm_transpose μ μ K (pull g) (pull f)).symm.trans
    (congrArg (fun H => kernelForm μ μ H (pull f) (pull g)) e)

theorem matrix_bound {X : Type} [Fintype X] (P : FiniteLaw (X × X)) (m : FiniteLaw X)
    (rows : ∀ x,mX P x=m.weight x ∧ mY P x=m.weight x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v,m.expect u=0 → m.expect v=0 → |form P u v| ≤ c*nrm m u*nrm m v) :
    CentredNorm m.weight (Strict.matrixOf P) c := by
  apply Sarkozy.NormBoundsPaper2.centredNorm_of_form m.nonneg (fun a b => P.nonneg (a,b)) (fun x => (rows x).1) (fun x => (rows x).2) hc
  intro u v hu hv
  change |u ⬝ᵥ ((Strict.matrixOf P) *ᵥ v)| ≤ _
  rw [Strict.matrix_form,Strict.nrm_sum,Strict.nrm_sum]
  exact h u v hu hv

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hn : ∀ i,(injLabellings (ZMod (pr i)) (G k (Fin 1))).Nonempty)
variable (hn₂ : ∀ i,(injLabellings (ZMod (pr i)) (G k (Fin 2))).Nonempty)
variable (hp : ∀ i,2^47 ≤ pr i) (h3 : ∀ i,pr i%4=3) (w : Target.Weil) (h4 : ∀ i,FourCycleBound (pr i))
variable (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)

include h3 hp w h4 hn hn₂ hc in
theorem physical_block_comparison (r : ℝ) (r0 : 0 ≤ r) (hr : ∀ i,rp (pr i) ≤ r) (small : r ≤ 1/1000)
    (skew : Bool) (f g : (∀ i,HalfSpace (pr i) k) → ℝ) :
    let P := fun i => Strict.matrixOf (chosen (hp i) (h3 i) w (h4 i) (hn i) (hn₂ i) φ hc).pair
    let O := fun i => Strict.matrixOf (originalPair (hn₂ i))
    let m := fun i => (oldMarginal (hn₂ i)).weight
    |chg P O (1/2) (if skew then -(1/2) else 1/2) (if skew then 0 else 1) f g|  ≤ 
      (printedPrice k skew:ℝ)*r*√(NormBoundsPaper2.ip m f f)*√(NormBoundsPaper2.ip m g g) := by
  intro P O m
  let R := fun i => chosen (hp i) (h3 i) w (h4 i) (hn i) (hn₂ i) φ hc
  let s := (printedPrice k skew:ℝ)
  let α : ℝ := if skew then -(1/2) else 1/2
  let β : ℝ := if skew then 0 else 1
  have slo : (1/2:ℝ) ≤ s := by
    dsimp only [s]
    have h := (Rat.cast_le (K:=ℝ)).mpr (show 1/2 ≤ printedPrice k skew by cases skew <;> fin_cases k <;> decide +kernel)
    push_cast at h
    exact h
  have s0 : 0 ≤ s := by linarith
  have hP : IsCoupling m P := ⟨fun i x => (R i).left x,fun i y => (R i).right y⟩
  have hO : IsCoupling m O := ⟨fun i x => (original_marginals (hn₂ i) x).1,fun i y => (original_marginals (hn₂ i) y).2⟩
  have both (i : ι) : CentredNorm (m i) (P i) (9*r) ∧ CentredNorm (m i) (O i) (5*r) := by
    have tr {a : ℝ} (a0 : 0 ≤ a) (u v : HalfSpace (pr i) k → ℝ) :
        a*rp (pr i)*nrm (oldMarginal (hn₂ i)) u*nrm (oldMarginal (hn₂ i)) v  ≤  a*r*nrm (oldMarginal (hn₂ i)) u*nrm (oldMarginal (hn₂ i)) v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) a0) (nrm_nonneg ..)) (nrm_nonneg ..)
    have b := prime_norms (hp i) (h3 i) w (h4 i) (hn i) (hn₂ i) φ hc (R i)
    exact ⟨matrix_bound _ _ (fun x => ⟨(R i).left x,(R i).right x⟩) (by positivity)
        (fun u v hu hv => ((b u v hu hv).2).trans (tr (by norm_num) u v)),
      matrix_bound _ _ (original_marginals (hn₂ i)) (by positivity)
        (fun u v hu hv => ((b u v hu hv).1).trans (tr (by norm_num) u v))⟩
  have multi : (abs (1/2:ℝ)+abs α)*(9*r)^2+abs β*(5*r)^2 ≤ s*r := by
    have v := mul_le_mul_of_nonneg_right small r0
    have u := mul_le_mul_of_nonneg_right slo r0
    cases skew <;> norm_num [α,β] <;> nlinarith only [v,u,r0]
  have one (i) (u v : HalfSpace (pr i) k → ℝ) (_ : ∑ x,m i x*u x=0) (_ : ∑ x,m i x*v x=0) :
      |chg1 (P i) (O i) (1/2) α β u v|  ≤  s*r*√(∑ x,m i x*u x^2)*√(∑ x,m i x*v x^2) := by
    let M := oldMarginal (hn₂ i)
    have b := prime_comparison (hp i) (h3 i) w (h4 i) (hn i) (hn₂ i) φ hc (R i) u v
    dsimp only at b
    rw [original_symmetric (hn i) (hn₂ i) (h3 i) u v] at b
    have pay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) s0)
      (nrm_nonneg M u)) (nrm_nonneg M v)
    change |chg1 (Strict.matrixOf (R i).pair) (Strict.matrixOf (originalPair (hn₂ i))) (1/2) α β u v| ≤ s*r*√(∑ x,M.weight x*u x^2)*√(∑ x,M.weight x*v x^2)
    rw [chg1,Strict.matrix_form,Strict.matrix_form,Strict.matrix_form,Strict.nrm_sum,Strict.nrm_sum]
    cases skew
    · apply le_trans _ ((b.1).trans pay)
      apply le_of_eq; congr 1; norm_num [α,β,form];ring
    · apply le_trans _ ((b.2).trans pay)
      apply le_of_eq; congr 1; norm_num [α,β,form];ring
  exact change_le (m:=m) (fun i => (oldMarginal (hn₂ i)).nonneg) (fun i => (oldMarginal (hn₂ i)).total)
    hP hO (fun i x y => (R i).pair.nonneg (x,y)) (fun i x y => (originalPair (hn₂ i)).nonneg (x,y))
    (by cases skew <;> norm_num [α,β] : 1/2+α=β) (by positivity : 0 ≤ 9*r) (by linarith : 9*r ≤ 1)
    (by positivity : 0 ≤ 5*r) (by linarith : 5*r ≤ 1) (fun i => (both i).1) (fun i => (both i).2)
    (mul_nonneg s0 r0) multi one (fun _ _ => 0) f g

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
