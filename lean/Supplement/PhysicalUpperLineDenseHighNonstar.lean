module

public import Supplement.PhysicalUpperLineDenseHighExtraction
public import Supplement.PhysicalUpperLineDensePivot
public import Supplement.PhysicalUpperLineDenseChartDensity
public import Sarkozy.SpectralD.StarMatrixExpansion

/-! A uniform signed two-edge extraction bound for the actual rational
coefficients on the eighteen-site half chart, with no power-set replay. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
set_option maxRecDepth 10000
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

def occupied (D : Insertion.Coeff) := univ.filter (fun e : I × I => D e.1 e.2≠0)
def signs (i j : I) : ℤ := if i < j then 1 else if j < i then -1 else 0
private theorem sign_facts : (∀ i j, signs i j=0 ∨ signs i j=1 ∨ signs i j= -1) ∧ (∀ i j, signs j i = -signs i j) := by decide +kernel

theorem old_support : ∀ s, (occupied (original s)).card≤78 ∧ ∀ e∈occupied (original s), signs e.1 e.2 ≠ 0 := by decide +kernel
theorem component_support : ∀ v a, (occupied (component v a)).card≤78 ∧ ∀ e∈occupied (component v a), signs e.1 e.2 ≠ 0 := by decide +kernel

variable {p : ℕ} [Fact p.Prime] {s : Bool}
noncomputable def nonstar (D : Insertion.Coeff) (x y : I → ZMod p) :=
  ∑ E ∈ nonstars (occupied D), expTerm (fun i j => (D i j:ℝ)) E x y

private theorem term (D : Insertion.Coeff) (h : ∀ i j,|D i j|≤1) (h3 : p%4=3)
    (S : Finset (I × I)) (supp : ∀ e∈S,signs e.1 e.2 ≠ 0) :
    ∃ c : ℝ, |c|≤1 ∧ ∀ x y : I → ZMod p,
      expTerm (fun i j => (D i j:ℝ)) S x y=c*∏ e∈S,chiPair signs e x y := by
  let a := fun e : I × I => (D e.1 e.2:ℝ)*(signs e.1 e.2:ℝ)
  refine ⟨∏ e∈S,a e,?_,?_⟩
  · rw [Finset.abs_prod]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro e he
    have c : |(D e.1 e.2:ℝ)|≤1 := by exact_mod_cast h e.1 e.2
    rcases (sign_facts.1 e.1 e.2).resolve_left (supp e he) with l|l <;> simpa [a,l] using c
  · intro x y
    rw [expTerm,←prod_mul_distrib]
    apply prod_congr rfl
    intro e he
    rcases (sign_facts.1 e.1 e.2).resolve_left (supp e he) with l|l
    · simp [a,l,chiPair,chiRe]
    · change _=a e*chiRe ((signs e.1 e.2:ZMod p)*(y e.2-x e.1))
      simp [a,l,chiRe_neg (p:=p) (by omega) h3]

theorem nonstar_bound (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : 2^128≤p) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (h : ∀ i j,|D i j|≤1) (supp : (occupied D).card≤78 ∧ ∀ e∈occupied D,signs e.1 e.2≠0)
    (f g : (I → ZMod p) → ℝ) :
    let μ := halfLaw hn
    |μ.expect (fun x => f x*μ.expect (fun y => nonstar D x y*g y))| ≤
      (2:ℝ)^94*(Real.sqrt p)⁻¹^2*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2)) := by
  let μ := halfLaw hn
  let per := (2:ℝ)^16*(Real.sqrt p)⁻¹^2*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2))
  have pc : 0≤per := by dsimp [per]; positivity
  have price (S) (hi : S∈nonstars (occupied D)) :
      |μ.expect (fun x => f x * μ.expect (fun y => expTerm (fun i j => (D i j:ℝ)) S x y*g y))|≤per := by
    obtain ⟨sub,ns⟩ := mem_nonstars.mp hi
    have sn := fun e he => supp.2 e (sub he)
    obtain ⟨c,hc,rep⟩ := term D h h3 S sn
    simp only [rep,mul_assoc,FiniteLaw.expect_const_mul]
    have switch (x : I → ZMod p) : f x*(c*μ.expect (fun y => (∏ e∈S,chiPair signs e x y)*g y)) =
      c*(f x*μ.expect (fun y => (∏ e∈S,chiPair signs e x y)*g y)) := by ring
    simp only [switch,FiniteLaw.expect_const_mul,abs_mul]
    have core := monomial hW h4 hp (halfGraph s) signs sign_facts.1 sign_facts.2 (degree_le s) (by decide) (chart_nonempty hn) S ns sn f g
    exact (mul_le_mul hc core (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have card : (nonstars (occupied D)).card ≤ 2^78 :=
    (card_filter_le _ _).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by omega) supp.1))
  dsimp only
  simp only [nonstar,sum_mul,cmp_expect_sum,mul_sum]
  calc _ ≤ ∑ S∈nonstars (occupied D),|μ.expect (fun x => f x*μ.expect (fun y => expTerm (fun i j => (D i j:ℝ)) S x y*g y))| :=
             abs_sum_le_sum_abs _ _
       _ ≤ ∑ _S∈nonstars (occupied D),per := sum_le_sum price
       _ = ((nonstars (occupied D)).card:ℝ)*per := by rw [sum_const,nsmul_eq_mul]
       _ ≤ (2:ℝ)^78*per := mul_le_mul_of_nonneg_right (by exact_mod_cast card) pc
       _ = _ := by dsimp [per,μ]; ring

private theorem star_count : (starSets I).card≤2^24 := by
  have supports_bound : (supports I).card≤2^18 := (card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_finset,Fintype.card_fin])
  have lefts : (leftSets I).card≤18*2^18 := (card_image_le.trans ((card_product ..).le)).trans (Nat.mul_le_mul (by simp) supports_bound)
  have rights : (rightSets I).card≤2^18*18 := (card_image_le.trans ((card_product ..).le)).trans (Nat.mul_le_mul supports_bound (by simp))
  have pairs : (pairSets I).card≤18*18 := card_image_le.trans (by simp)
  exact ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add pairs lefts)) rights)).trans (by decide)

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

private theorem stars_nonempty (U : Type*) [Fintype U] [DecidableEq U] :
    ∀ S ∈ starSets U, S.Nonempty := by
  intro S hS
  apply nonempty_iff_ne_empty.mpr
  rintro rfl
  exact empty_not_star U hS

private theorem subset_price (hW : WeilBound (ZMod p)) (hp : 2^128≤p) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (h : ∀ i j,|D i j|≤1) (supp : (occupied D).card≤78 ∧ ∀ e∈occupied D,signs e.1 e.2≠0)
    (T : Finset (Finset (I×I))) (nc : ∀ S∈T,S.Nonempty) (sz : T.card≤2^24)
    (f g : (I → ZMod p) → ℝ) :
    let μ := halfLaw hn
    |μ.expect (fun x => f x*μ.expect (fun y => (∑ S∈T,expTerm (fun i j=>(D i j:ℝ)) S x y)*g y))| ≤
      (2:ℝ)^35*(Real.sqrt p)⁻¹*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2)) := by
  let μ := halfLaw hn
  let per := (2:ℝ)^11*(Real.sqrt p)⁻¹*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2))
  have pc : 0≤per := by dsimp [per]; positivity
  have price (S : Finset (I×I)) (hi : S∈T) :
      |μ.expect (fun x => f x * μ.expect (fun y => expTerm (fun i j => (D i j:ℝ)) S x y*g y))|≤per := by
    by_cases sub : S⊆occupied D
    · have sn := fun e he=>supp.2 e (sub he)
      have ne := nc S hi
      obtain ⟨c,hc,rep⟩ := term D h h3 S sn
      simp only [rep,mul_assoc,FiniteLaw.expect_const_mul]
      have switch (x : I → ZMod p) : f x*(c*μ.expect (fun y => (∏ e∈S,chiPair signs e x y)*g y)) =
        c*(f x*μ.expect (fun y => (∏ e∈S,chiPair signs e x y)*g y)) := by ring
      simp only [switch,FiniteLaw.expect_const_mul,abs_mul]
      have core := monomial_one hW hp (halfGraph s) signs sign_facts.1 sign_facts.2 (degree_le s) (by decide) (chart_nonempty hn) S ne sn f g
      exact (mul_le_mul hc core (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have zero (x y : I → ZMod p) : expTerm (fun i j => (D i j:ℝ)) S x y=0 := by
        obtain ⟨e,he,hu⟩ := not_subset.mp sub
        have z : D e.1 e.2=0 := by simpa only [occupied,mem_filter,mem_univ,true_and,not_not] using hu
        exact prod_eq_zero he (by simp [z])
      simpa only [zero,zero_mul,FiniteLaw.expect_const,mul_zero,abs_zero] using pc
  dsimp only
  simp only [sum_mul,cmp_expect_sum,mul_sum]
  calc _ ≤ ∑ S∈T,|μ.expect (fun x => f x*μ.expect (fun y => expTerm (fun i j => (D i j:ℝ)) S x y*g y))| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _S∈T,per := sum_le_sum price
       _ = (T.card:ℝ)*per := by rw [sum_const,nsmul_eq_mul]
       _ ≤ (2:ℝ)^24*per := mul_le_mul_of_nonneg_right (by exact_mod_cast sz) pc
       _ = _ := by dsimp [per,μ]; ring

/-- There are at most 2^24 complete stars on eighteen labels. Off-support
monomials vanish, and every remaining star has a single-edge witness. -/
theorem star_bound (hW : WeilBound (ZMod p)) (hp : 2^128≤p) (h3 : p%4=3)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff)
    (h : ∀ i j,|D i j|≤1) (supp : (occupied D).card≤78 ∧ ∀ e∈occupied D,signs e.1 e.2≠0)
    (f g : (I → ZMod p) → ℝ) :
    let μ := halfLaw hn
    |μ.expect (fun x => f x*μ.expect (fun y => softStarPart (fun i j=>(D i j:ℝ)) x y*g y))| ≤
      (2:ℝ)^35*(Real.sqrt p)⁻¹*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2)) := by
  simpa only [softStarPart_eq_sum_starSets] using
    subset_price hW hp h3 hn D h supp (starSets I) (stars_nonempty I) star_count f g

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
