module

public import Supplement.PhysicalUpperSoftNineHalf
public import Sarkozy.SpectralD.StarMatrixExpansion

/-! The raw physical soft density in its nine-label chart is the constant,
the complete stars and the nonstars, less the entire cross-collision kernel.
Only subsets of the actual nonzero entries enter the nonstar sum. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.PartVRecords
open scoped BigOperators
set_option maxRecDepth 4000
variable {p : ℕ} [Fact p.Prime]

def occupied (D : Coeff) := univ.filter (fun e : I × I => D e.1 e.2≠0)
def nonstarSets (D : Coeff) := (occupied D).powerset \ insert ∅ (starSets I)
noncomputable def nonstarSum (D : Coeff) (x y : I → ZMod p) : ℝ :=
  ∑ E ∈ nonstarSets D, expTerm (fun i j => (D i j:ℝ)) E x y
noncomputable def collisionPart (D : Coeff) (x y : I → ZMod p) : ℝ :=
  if ∀ i j,x i≠y j then 0 else softKer (fun i j => (D i j:ℝ)) x y

private theorem empty_not_star (U : Type*) [Fintype U] [DecidableEq U] : (∅ : Finset (U × U)) ∉ starSets U := by
  intro h
  simp only [starSets,mem_union] at h
  rcases h with h|h
  · rcases h with h|h
    · obtain ⟨_,_,he⟩ := mem_image.mp h
      simp at he
    · obtain ⟨⟨i,S⟩,hs,he⟩ := mem_image.mp h
      have h2 : 2≤S.card := mem_supports.mp (mem_product.mp hs).2
      have hc : (leftStar i S).card=0 := congrArg Finset.card he
      rw [card_leftStar] at hc
      omega
  · obtain ⟨⟨S,j⟩,hs,he⟩ := mem_image.mp h
    have h2 : 2≤S.card := mem_supports.mp (mem_product.mp hs).1
    have hc : (rightStar S j).card=0 := congrArg Finset.card he
    rw [card_rightStar] at hc
    omega

private theorem off_support (D : Coeff) {E : Finset (I × I)} (ho : ¬ E ⊆ occupied D) (x y : I → ZMod p) :
    expTerm (fun i j => (D i j:ℝ)) E x y=0 := by
  obtain ⟨e,he,hz⟩ := not_subset.mp ho
  have zero : D e.1 e.2=0 := by simpa [occupied] using hz
  exact prod_eq_zero he (by simp [zero])

private theorem split_sum {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (Finset α))
    (M : Finset α) (f : Finset α → ℝ) (he : ∅∉S) (hf : f ∅=1)
    (hz : ∀ E, ¬E ⊆ M → f E=0) :
    (∑ E ∈ (univ : Finset α).powerset,f E)=1+(∑ E ∈ S,f E)+(∑ E ∈ M.powerset \ insert ∅ S,f E) := by
  classical
  let A := (univ : Finset α).powerset
  let T := insert ∅ S
  have sub : T⊆A := fun E _ => mem_powerset.mpr (subset_univ E)
  have small : M.powerset \ T ⊆ A \ T := sdiff_subset_sdiff (powerset_mono.mpr (subset_univ _)) (by rfl)
  have eq : (∑ E ∈ A \ T,f E)=∑ E ∈ M.powerset \ T,f E := by
    apply (sum_subset small ?_).symm
    intro E hE hn
    exact hz E (fun h => hn (mem_sdiff.mpr ⟨mem_powerset.mpr h,(mem_sdiff.mp hE).2⟩))
  change (∑ E ∈ A,f E)=_
  rw [←sum_sdiff sub (f:=f),eq,show T=insert ∅ S from rfl,sum_insert he,hf]
  ring

theorem full_expansion (D : Coeff) (x y : I → ZMod p) :
    softKer (fun i j => (D i j:ℝ)) x y =
      1+softStarPart (fun i j => (D i j:ℝ)) x y+nonstarSum D x y := by
  rw [softKer_expand,softStarPart_eq_sum_starSets]
  exact split_sum (starSets I) (occupied D) (fun E => expTerm (fun i j => (D i j:ℝ)) E x y)
    (empty_not_star I) (by simp [expTerm]) (fun _ h => off_support D h x y)

theorem raw_expansion (D : Coeff) (x y : I → ZMod p) :
    Hdense (fun i j => (D i j:ℝ)) x y =
      1+softStarPart (fun i j => (D i j:ℝ)) x y+nonstarSum D x y-collisionPart D x y := by
  rw [←full_expansion]
  unfold Hdense collisionPart softKer
  rw [Fintype.prod_prod_type]
  by_cases h : ∀ i j,x i≠y j
  · rw [ite_eq_left h,ite_eq_left h,one_mul,sub_zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,zero_mul,sub_self]

/-- The dense kernel used for the physical repair, expressed in the same
chart that prices the stars, nonstars and collisions. -/
theorem raw_chart {k : Fin 3} (φ : Pat (st k)) (x y : HalfSpace p k) :
    rawKernel φ (x,y) = Hdense (fun i j => (new φ i j : ℝ))
      (fun i => x (halfChart k i)) (fun j => y (halfChart k j)) := by
  let e := (chart k).trans (coord k).symm
  have eq (i : I) : coord k (e i)=chart k i := (coord k).apply_symm_apply _
  have coord_eq (z : HalfSpace p k) (i : I) : coordinates z (e i)=z (halfChart k i) := by
    change z (slot (coord k (e i)) 0)=z (slot (chart k i) 0)
    rw [eq]
  have dd : (∀ i j,coordinates x i≠coordinates y j) ↔ (∀ i j,x (halfChart k i)≠y (halfChart k j)) := by
    constructor
    · intro h i j
      simpa only [coord_eq] using h (e i) (e j)
    · intro h i j
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective j
      simpa only [coord_eq] using h a b
  unfold rawKernel Hdense
  apply congrArg₂ (· * ·)
  · by_cases h : ∀ i j,coordinates x i≠coordinates y j
    · rw [ite_eq_left h,ite_eq_left (dd.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt dd.mpr h)]
  rw [←e.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  rw [←e.prod_comp]
  apply prod_congr rfl
  intro j _
  simp only [matrix,eq,new,coord_eq]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
