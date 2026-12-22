module

public import Supplement.SelectedUpperRowLayerCycleLaw

/-! Retain both signed four-pin Weil estimates for the exact three-site
cycle completion coordinates and compare them with the two-pin boxes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem options_enclosure (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2)) (t : Fin 2) (x : T p) (hx : Row b t x) (j : Fin 3) :
    (p:ℝ)-11*√p ≤ 16*(options b t x j).card ∧ 16*((options b t x j).card:ℝ) ≤ p+11*√p := by
  let a := prev j
  let d := next j
  let roots : Fin 4→ZMod p := ![b t a,b t d,x a,x d]
  let s : Fin 4→ℤ := ![1,-1,1,-1]
  let L := M b ∪ univ.image x
  have ad : a≠d := (by decide : ∀ i:Fin 3,prev i≠next i) j
  have pair : b t a≠b t d := fun e=>ad (congrArg Prod.snd (@hb (t,a) (t,d) e))
  have out (i k : Fin 3) : x i≠b t k := fun e=>(hx i).1 (e ▸ mem_image_of_mem _ (mem_univ (t,k)))
  have xx : x a≠x d := fun e=>ad (row_injective h3 hx e)
  have hinj : Function.Injective roots := by
    intro i k eq
    fin_cases i <;> fin_cases k <;> first | rfl | exact (pair eq).elim | exact (pair eq.symm).elim | exact (xx eq).elim | exact (xx eq.symm).elim | exact (out _ _ eq).elim | exact (out _ _ eq.symm).elim
  have bl (i) : b t i ∈ L := mem_union_left _ (mem_image_of_mem _ (mem_univ (t,i)))
  have xl (i) : x i ∈ L := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have ub : (M b).card≤6 := card_image_le.trans (by decide : (univ : Finset (Fin 2×Fin 3)).card≤6)
  have ux : (univ.image x).card≤3 := card_image_le.trans (by decide : (univ : Finset (Fin 3)).card≤3)
  have l9 : (L.card:ℝ)≤9 := by exact_mod_cast ((card_union_le ..).trans (Nat.add_le_add ub ux))
  have W4 := (extension_bounds W roots hinj s (fun i=>by fin_cases i <;> decide)
    L (fun i=>by fin_cases i <;> first | exact bl _ | exact xl _))
  norm_num [gradedA,gradedB,ZMod.card] at W4
  have inclus : admissible roots s L ⊆ options b t x j := by
    intro u hu
    simp only [admissible,mem_filter,mem_univ,true_and] at hu
    obtain ⟨N,E⟩ := hu
    have nM : u∉M b := fun m=>N (mem_union_left _ m)
    have nx (i) : x i≠u := fun e=>N (e ▸ xl i)
    have fwd (k : ZMod p) (q : quadraticChar (ZMod p) (u-k)= -1) : edge u k := by
      have r := ReservedFold.chi_rev h3 k u
      change quadraticChar (ZMod p) (k-u)=1;omega
    exact mem_filter.mpr ⟨mem_univ _,⟨nM,E 0,fwd _ (E 1)⟩,nx,E 2,fwd _ (E 3)⟩
  have back : options b t x j ⊆ admissible roots s L := by
    intro u hu
    obtain ⟨_,⟨nu,e0,e1⟩,nx,e2,e3⟩ := mem_filter.mp hu
    have out : u∉L := by
      intro h
      rcases mem_union.mp h with q|q
      · exact nu q
      · obtain ⟨i,_,e⟩ := mem_image.mp q
        exact nx i e
    have rev (k : ZMod p) (q : edge u k) : quadraticChar (ZMod p) (u-k)= -1 := by
      have h := ReservedFold.chi_rev h3 k u
      change quadraticChar (ZMod p) (k-u)=1 at q
      omega
    simp only [admissible,mem_filter,mem_univ,true_and]
    refine ⟨out,?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact rev _ e1
    · exact e2
    · exact rev _ e3
  rw [Subset.antisymm inclus back] at W4
  have hi : (10:ℝ)^14≤p := by exact_mod_cast hp
  have big : (10^7:ℝ) ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr (by linarith)
  constructor <;> linarith only [W4.1,W4.2,l9,big]

theorem option_ratio (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) (x : T p) (hx : Row b t x) (j : Fin 3) :
    let r := (√(p:ℝ))⁻¹
    let z := 4*((options b t x j).card:ℝ)/(allowed b t j).card
    1-20*r ≤ z ∧ z ≤ 1+20*r := by
  intro r z
  obtain ⟨lo,hi⟩ := options_enclosure hp h3 W b hb t x hx j
  obtain ⟨L,U⟩ := allowed_card h3 W b hb t j
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)
  have sr : 10^7 ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr (by linarith)
  have pos : 0 < √(p:ℝ) := by linarith
  have A : 0 < ((allowed b t j).card:ℝ) := by linarith
  have pr : (p:ℝ)*r=√(p:ℝ) := by dsimp only [r];field_simp;linarith only [sq]
  have rp : 0≤r := inv_nonneg.mpr pos.le
  have ru : r ≤ 1/10000000 := by dsimp only [r];rw [←one_div,div_le_div_iff₀ pos (by norm_num : (0:ℝ)<10000000)];linarith
  constructor
  · apply (le_div_iff₀ A).mpr
    have e := mul_le_mul_of_nonneg_left U (by linarith : 0≤1-20*r)
    nlinarith only [e,pr,lo,sr,rp]
  · apply (div_le_iff₀ A).mpr
    have e := mul_le_mul_of_nonneg_left L (by linarith : 0≤1+20*r)
    nlinarith only [e,pr,hi,sr,ru]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
