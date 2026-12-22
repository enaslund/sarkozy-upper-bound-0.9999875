module

public import Supplement.PhysicalUpperLineDenseHighExpansion
public import Sarkozy.Cuts.Tilt

/-! All cross collisions cost at most 324 times the sup of the dense product
over p. This uses both one-coordinate uniform marginals of the half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.UpperReference.UpperStars
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.Cuts
variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem soft_bounds (D : Insertion.Coeff) (h : ∀ i j,|D i j|≤1) (hc : (occupied D).card≤78)
    (x y : I → ZMod p) : 0 ≤ softKer (fun i j => (D i j:ℝ)) x y ∧ softKer (fun i j => (D i j:ℝ)) x y≤2^78 := by
  let term := fun e : I × I => 1+(D e.1 e.2:ℝ)*chiRe (y e.2-x e.1)
  have point (e : I × I) : 0≤term e ∧ term e≤2 := by
    have v : |(D e.1 e.2:ℝ)|≤1 := by exact_mod_cast h e.1 e.2
    have ab := (abs_le.mp ((abs_mul ..).trans_le (mul_le_mul v (abs_chiRe_le (y e.2-x e.1)) (abs_nonneg _) zero_le_one)))
    dsimp only [term]
    constructor <;> linarith only [ab.1,ab.2]
  have eq : softKer (fun i j => (D i j:ℝ)) x y=∏ e∈occupied D,term e := by
    unfold softKer
    apply (prod_subset (subset_univ _) ?_).symm
    intro e _ he
    have hz : D e.1 e.2=0 := by simpa [occupied] using he
    simp [hz]
  rw [eq]
  refine ⟨prod_nonneg (fun e _ => (point e).1),?_⟩
  calc _ ≤ ∏ _e∈occupied D,(2:ℝ) := prod_le_prod₀ (fun e _ => (point e).1) (fun e _ => (point e).2)
       _ = _ := prod_const _
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc

private def hits (x y : I → ZMod p) : ℝ := ∑ i,∑ j,if x i=y j then 1 else 0

omit [Fact p.Prime] in
private theorem hits_symm (x y : I → ZMod p) : hits x y=hits y x := by
  unfold hits
  rw [sum_comm]
  simp_rw [eq_comm]

private theorem hits_mean (hn : (injLabellings (ZMod p) (G s)).Nonempty) (x : I → ZMod p) :
    (halfLaw hn).expect (hits x) = 324/p := by
  have one (i j : I) : (halfLaw hn).expect (fun y => if x i=y j then (1:ℝ) else 0)=1/p := by
    have h := Sarkozy.PartV.graphLaw_vertex_uniform (halfGraph s) (chart_nonempty hn) j (fun t => if x i=t then (1:ℝ) else 0)
    rw [h,FiniteLaw.expect_uniform]
    simp [ZMod.card,one_div]
  unfold hits
  simp only [ExtractionK.cmp_expect_sum,one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem collision_form (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (h : ∀ i j,|D i j|≤1) (hc : (occupied D).card≤78) (f g : (I → ZMod p) → ℝ) :
    let μ := halfLaw hn
    |μ.expect (fun x => μ.expect (fun y => f x * collisionPart D x y * g y))| ≤
      ((324*2^78:ℝ)/p)*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let K := collisionPart (p:=p) D
  have pt (x y : I → ZMod p) : 0≤K x y ∧ K x y ≤ 2^78*hits x y := by
    have nn : 0≤hits x y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    by_cases dis : ∀ i j,x i≠y j
    · rw [show K x y=0 from ite_eq_left dis]
      exact ⟨le_rfl,mul_nonneg (by norm_num) nn⟩
    · push Not at dis
      obtain ⟨i,j,eq⟩ := dis
      have present : (if x i=y j then (1:ℝ) else 0) ≤ hits x y := by
        apply (single_le_sum (s:=univ) (f:=fun k : I => if x i=y k then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) (mem_univ j)).trans
        apply single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) (mem_univ i)
      rw [ite_eq_left eq] at present
      have sc := soft_bounds D h hc x y
      rw [show K x y=softKer (fun i j => (D i j:ℝ)) x y from ite_eq_right (fun all => all i j eq)]
      exact ⟨sc.1,sc.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left present (by norm_num : (0:ℝ)≤2^78))⟩
  have bound {x : I → ZMod p} {F : (I → ZMod p) → ℝ} (b : ∀ y,F y≤2^78*hits x y) : μ.expect F ≤ 324*2^78/p :=
    (μ.expect_mono b).trans_eq (by rw [FiniteLaw.expect_const_mul,hits_mean hn]; ring)
  have sch := schur_kernel μ μ K (fun x y => (pt x y).1)
    (fun x => bound (x:=x) (fun y => (pt x y).2))
    (fun x => bound (x:=x) (fun y => by rw [hits_symm x y]; exact (pt y x).2)) f g
  rwa [Real.sqrt_mul_self (by positivity : (0:ℝ)≤324*2^78/p)] at sch

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
