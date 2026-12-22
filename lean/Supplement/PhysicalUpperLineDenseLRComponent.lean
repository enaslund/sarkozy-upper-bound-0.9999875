module
public import Supplement.PhysicalUpperLineDenseLRMatrix
public import Supplement.PhysicalUpperLineDenseLowRLStars
import all Supplement.PhysicalUpperLineDenseLowRLStars

/-! Installing the LR envelope on the actual eighteen-site coefficient matrix,
with all keys outside the proved synthesis dictionary removed at zero. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.PartV Sarkozy.Cuts Sarkozy.Recentering
open WeakExtraction
variable {p : ℕ} [Fact p.Prime]
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def direction (flip : Bool) (D : Insertion.Coeff) (i j : I) := if flip then D j i else D i j
private def nearOf (flip : Bool) (D : Insertion.Coeff) (i : I) := univ.filter fun j=>direction flip D i j≠0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem mask_cover : ∀ (flip : Bool) (i : I),
    ((if flip then colAdj i else rowAdj i).powerset.filter fun S=>2≤S.card)⊆dictionary 0 := by decide +kernel

private theorem nz_implies (a : Fin 4) (flip : Bool) (i j : I) (nz : direction flip (component 0 a) i j≠0) :
    j∈if flip then coverRowH base i else intH base i := by
  let D:=component 0 a
  cases flip
  · exact mem_filter.mpr ⟨mem_univ _,Forest.subset 0 a (mem_filter.mpr ⟨mem_univ _,nz⟩)⟩
  · exact mem_filter.mpr ⟨mem_univ _,Forest.subset 0 a (mem_filter.mpr ⟨mem_univ _,nz⟩)⟩

private theorem cover (a : Fin 4) (flip : Bool) (i : I) :
    ((nearOf flip (component 0 a) i).powerset.filter fun S=>2≤S.card)⊆dictionary 0 := by
  intro S hs
  obtain ⟨hS,hcard⟩:=mem_filter.mp hs
  have nearby : nearOf flip (component 0 a) i⊆if flip then colAdj i else rowAdj i := by
    intro j hj
    simpa only [rowAdj_ok,colAdj_ok] using (nz_implies a flip i j (mem_filter.mp hj).2)
  exact mask_cover flip i (mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hS).trans nearby),hcard⟩)

private theorem unit (a : Fin 4) (flip : Bool) (i j : I) : |(direction flip (component 0 a) i j:ℝ)|≤1 := by
  cases flip
  · exact_mod_cast Insertion.External.component_unit 0 a i j
  · exact_mod_cast Insertion.External.component_unit 0 a j i

private theorem arm_entry (a : Fin 4) (flip : Bool) (i : I) (S : Finset I) :
    |∏ j∈S,(direction flip (component 0 a) i j:ℝ)|≤(leaves i S:ℝ) := by
  let A:=if flip then coverRowH base i else intH base i
  by_cases sub : S⊆A
  · have h : S⊆intH base i ∨ S⊆coverRowH base i := by
      cases flip
      · exact Or.inl sub
      · exact Or.inr sub
    simp only [leaves_eq,ite_eq_left h,Nat.cast_one,abs_prod]
    exact prod_le_one₀ (fun _ _=>abs_nonneg _) (fun j _=>unit a flip i j)
  · obtain ⟨j,hj,no⟩:=not_subset.mp sub
    have zero : direction flip (component 0 a) i j=0 := by
      by_contra h
      exact no (nz_implies a flip i j h)
    rw [prod_eq_zero hj (by rw [zero,Rat.cast_zero]),abs_zero]
    exact Nat.cast_nonneg _

private theorem single_entry (a : Fin 4) (i j : I) : |(component 0 a i j:ℝ)|≤(singles i j:ℝ) := by
  by_cases z : component 0 a i j=0
  · rw [z,Rat.cast_zero,abs_zero]
    exact Nat.cast_nonneg _
  · have e : (i,j)∈base := Forest.subset 0 a (mem_filter.mpr ⟨mem_univ _,z⟩)
    simp only [singles,ite_eq_left (Or.inl e),Nat.cast_one]
    exact unit a false i j

private noncomputable abbrev d (a : Fin 4) (i j : I) : ℝ := component 0 a i j
private noncomputable abbrev M (a : Fin 4) : Key→Key→ℂ :=
  matI (starM0 (softL (d a)) (softR (d a)) (dictionary 0)) (starM1 (d a) (dictionary 0))

private theorem norm (a : Fin 4) : NormLe (M a) 12 := by
  apply norm_of_entries
  intro i j
  rcases i with i|S <;> rcases j with j|T
  · simpa [M,matI,starM0,starM1,Complex.norm_real,Real.norm_eq_abs,envelope] using single_entry a i j
  · simpa [M,matI,starM0,starM1,Complex.norm_real,Real.norm_eq_abs,envelope,softL,abs_mul,direction,abs_prod] using
      arm_entry a false i T.1
  · simpa [M,matI,starM0,starM1,Complex.norm_real,Real.norm_eq_abs,envelope,softR,direction,abs_prod] using
      arm_entry a true j S.1
  · simp [M,matI,starM0,starM1,envelope]

private theorem off (a : Fin 4) (flip : Bool) (i : I) (S : Finset I) (hs : S∈supports I) (no : S∉dictionary 0) :
    ∏ j∈S,(direction flip (component 0 a) i j:ℝ)=0 := by
  have notSub : ¬S⊆nearOf flip (component 0 a) i := fun h=>no
    (cover a flip i (mem_filter.mpr ⟨mem_powerset.mpr h,mem_supports.mp hs⟩))
  obtain ⟨j,hj,z⟩:=not_subset.mp notSub
  have h : direction flip (component 0 a) i j=0 := by simpa [nearOf] using z
  exact prod_eq_zero hj (by rw [h,Rat.cast_zero])

private theorem sparse (a : Fin 4) : High.star (p:=p) (component 0 a)=
    starPart (d a) (softL (d a)) (softR (d a)) (dictionary 0) := by
  funext x y
  exact starPart_subset _ _ _ (dictionary_subset 0)
    (fun i S hs h=>off a false i S hs h) (fun S hs h j=>off a true j S hs h) x y

theorem star_centered (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 0))).Nonempty) (a : Fin 4)
    (f g : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    |High.form (halfLaw hn) (High.star (component 0 a)) f g|≤12.02*rp p*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ:=halfLaw hn
  let Γ:=1+((18+(dictionary 0).card-1:ℕ):ℝ)*gramPrice p
  let c: ((I→ZMod p)→ℝ)→((I→ZMod p)→ℂ):=fun t x=>(t x:ℂ)
  have fc (u : (I→ZMod p)→ℝ) (hu : μ.expect u=0) : cent μ.weight (c u)=c u := by
    funext x; simp only [cent,c,muE_ofReal,hu,Complex.ofReal_zero,sub_zero]
  have size (u : (I→ZMod p)→ℝ) : √(∑ x,μ.weight x*‖c u x‖^2)=nrm μ u := by
    rw [show (∑ x,μ.weight x*‖c u x‖^2)=μ.expect (fun x=>u x^2) from real_energy μ u,High.sqrt_energy]
  have eq (K F G) : kernelForm μ μ K F G=High.form μ K F G := (kernelForm_apply ..).trans (High.form_nested ..).symm
  have syn : Synthesis μ (dictionary 0) Γ := by
    intro L hL
    have z:=synthesis_on 0 hn (Function.Embedding.refl (Feat I (dictionary 0))) hp h3 w L hL
    simpa only [Function.Embedding.refl_apply,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
      StarMatrix.featKer_eq_features,Γ] using z
  have fee:=gramPrice_nonnegative p
  have M:=starPart_norm_le (by omega : p≠2) h3 μ.weight μ.nonneg μ.total (chart_affine hn)
    (d a) (softL (d a)) (softR (d a)) (dictionary 0) (by norm_num : (0:ℝ)≤12)
    (show 0≤Γ by dsimp [Γ]; positivity) (norm a) syn (c f) (c g)
  rw [←sparse,fc f hf,fc g hg,size f,size g] at M
  simp only [c,bil_ofReal,Complex.norm_real,Real.norm_eq_abs,eq] at M
  have z0: 18+(dictionary 0).card=198 := by simpa [isRL] using (dictionary_sizes (0:Fin 3)).1
  have z2: 18+(dictionary 2).card=282 := by simpa [isRL] using (dictionary_sizes (2:Fin 3)).1
  have cap:=Low.gamma (p:=p) hp
  rw [z2] at cap
  have bound : 12*Γ≤12.02 := by dsimp only [Γ]; rw [z0]; norm_num at cap ⊢; linarith only [cap,fee]
  have r0 : 0≤rp p := by unfold rp; positivity
  exact M.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right bound r0)) (nrm_nonneg ..)) (nrm_nonneg ..))
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
