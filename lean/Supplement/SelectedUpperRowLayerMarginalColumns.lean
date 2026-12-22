module

public import Supplement.SelectedUpperRowLayerMarginalExpansion

/-! The signed soft column integral differs from the exact pin-cell count
only at the six exposed coordinates, with their actual coincidence weights. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
  Sarkozy.ExtractionK
open LayerCycles (Y M)
open Exterior (Sign Pins fixed augmented)
variable {p : ℕ} [Fact p.Prime]
variable {B : Finset (ZMod p)} {pin : Pins p} {x : Flat p}

private theorem cell_split (hx : x∈pinLab B pin) (hm : ∀j v,pin j v≠0→v∈B)
    (s : Sign) (j : Fin 6) (t : ZMod p) :
    t∈pinAllowed (fixed B x) (augmented B pin x s) j ↔
    t∈pinAllowed B pin j ∧ t∉univ.image x ∧ ∀ i∈pinNY s j,
        quadraticChar (ZMod p) ((s i j:ZMod p)*(t-x i))=1 := by
  obtain ⟨inj,out,_⟩ := mem_pinLab_iff.mp hx
  simp only [pinAllowed,mem_filter,mem_univ,true_and,fixed,mem_union,not_or]
  constructor
  · rintro ⟨⟨n,v⟩,h⟩
    refine ⟨⟨n,fun a ha=>by simpa [augmented,hm _ _ ha] using h a (by simpa [augmented,hm _ _ ha] using ha)⟩,v,?_⟩
    intro i ci
    have eq : augmented B pin x s j (x i)=s i j := by simp [augmented,out,Exterior.extra_at _ inj]
    simpa only [eq] using h (x i) (eq ▸ (mem_filter.mp ci).2)
  · rintro ⟨⟨n,h⟩,v,links⟩
    refine ⟨⟨n,v⟩,?_⟩
    intro a ha
    by_cases m : a∈B
    · simpa [augmented,m] using h a (by simpa [augmented,m] using ha)
    have mem : a∈univ.image x := by by_contra e; exact ha (by simp [augmented,m,Exterior.extra_off _ _ _ e])
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    have eq : augmented B pin x s j (x i)=s i j := by simp [augmented,m,Exterior.extra_at _ inj]
    simpa only [eq] using links i (mem_filter.mpr ⟨mem_univ _,eq ▸ ha⟩)

private theorem soft_product (h3 : p%4=3) (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (x : Flat p) (j : Fin 6) (t : ZMod p) :
    (∏ i, (1+(s i j:ℝ)*chiR p (t-x i)))=pinOmega s x j t := by
  unfold pinOmega pinNY
  rw [Finset.prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases z : s i j=0
  · simp [z]
  rw [ite_eq_left z]
  have h := Coll.chiPair_eq h3 s (hs i j) x (fun _=>t)
  change ((quadraticChar (ZMod p) ((s i j:ZMod p)*(t-x i)):ℤ):ℝ)=_ at h
  rw [h]

private theorem hard_column (hx : x∈pinLab B pin) (hm : ∀j v,pin j v≠0→v∈B)
    (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (j : Fin 6) (t : ZMod p)
    (ht : t∈pinAllowed B pin j) :
    pinA s x j t = if t∈pinAllowed (fixed B x) (augmented B pin x s) j
      then 2^(pinNY s j).card else 0 := by
  classical
  simp only [pinA,cell_split hx hm,ht,true_and]
  by_cases collision : t∈univ.image x
  · simp [collision]
  simp only [collision,not_false_eq_true,true_and,ite_false]
  have factor (i : Fin 6) (hi : i∈pinNY s j) :
      1+((quadraticChar (ZMod p) ((s i j:ZMod p)*(t-x i)):ℤ):ℝ)=
        if quadraticChar (ZMod p) ((s i j:ZMod p)*(t-x i))=1 then 2 else 0 := by
    have sig := (hs i j).resolve_left (mem_filter.mp hi).2
    have ne := mul_ne_zero (pin_char_cast_ne_zero sig (F:=ZMod p))
      (sub_ne_zero.mpr (fun eq : t=x i=>collision (eq ▸ mem_image_of_mem _ (mem_univ i))))
    rcases quadraticChar_dichotomy ne with a|a <;> norm_num [a]
  unfold pinOmega
  rw [prod_congr rfl factor]
  split_ifs with ok
  · rw [prod_congr rfl (fun i hi=>ite_eq_left (ok i hi)),prod_const]
  · push Not at ok
    obtain ⟨i,hi,e⟩ := ok
    exact prod_eq_zero hi (ite_eq_right e)

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

noncomputable def ratio (b : Y p) (x : Flat p) (s : Sign) (j : Fin 6) : ℝ :=
  2^(pinNY s j).card*((pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s) j).card:ℝ)/
    (pinAllowed (M b) (pins b) j).card

theorem column_error (x : Flat p) (hx : x∈S b) (s : Sign)
    (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (j : Fin 6) (deg : (pinNY s j).card≤3) :
    |column (sites hp h3 W b hb) s x j - ratio b x s j| ≤ 240/(p:ℝ) := by
  let A := pinAllowed (M b) (pins b) j
  let D := pinAllowed (fixed (M b) x) (augmented (M b) (pins b) x s) j
  have sub : D⊆A := fun t ht=>(cell_split hx (pin_mem b) s j t).mp ht |>.1
  have eq : column (sites hp h3 W b hb) s x j=(∑t∈A,pinOmega s x j t)/(A.card:ℝ) := by
    unfold column
    rw [PinCoordinate.expect_unifOn,←cell b hb j]
    simp_rw [soft_product h3 s hs]
    rfl
  have hard : ∑t∈A,pinA s x j t=((D.card:ℝ)*2^(pinNY s j).card) := by
    rw [sum_congr rfl (fun t ht=>hard_column hx (pin_mem b) s hs j t ht),sum_ite_mem,
      inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
  have split (t : ZMod p) : pinOmega s x j t=pinA s x j t+pinB s x j t := by
    unfold pinA pinB;split_ifs <;> ring
  have bad : ∑t∈A,pinB s x j t≤48 := by
    unfold pinB
    rw [←sum_filter]
    apply (pin_coinc_sum_le s x (mem_pinLab.mp hx).1 j A).trans
    calc
      _ ≤ ∑_i : Fin 6,(2:ℝ)^3 := sum_le_sum fun i _=>pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have card : (p:ℝ)/5≤A.card := by
    unfold A
    rw [cell b hb j]
    linarith only [big,(LayerCycles.allowed_card h3 W b hb (order.symm j).1 (order.symm j).2).1]
  have pos : 0<(A.card:ℝ) := (div_pos p0 (by norm_num)).trans_le card
  rw [eq]
  simp_rw [split,sum_add_distrib,hard]
  change |(_+_)/(A.card:ℝ)-2^(pinNY s j).card*(D.card:ℝ)/A.card|≤_
  rw [←sub_div,show (D.card:ℝ)*2^(pinNY s j).card+∑t∈A,pinB s x j t -
    2^(pinNY s j).card*D.card=∑t∈A,pinB s x j t by ring,abs_of_nonneg
      (div_nonneg (sum_nonneg fun _ _=>pinB_nonneg ..) pos.le),div_le_div_iff₀ pos p0]
  linarith only [mul_le_mul_of_nonneg_right bad p0.le,card]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Marginal
