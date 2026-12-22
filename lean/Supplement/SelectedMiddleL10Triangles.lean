module

public import Supplement.SelectedMiddleL10Grid
public import Sarkozy.TraceMixing.Paley

/-! The physical L10 full graph is two oriented triangles. The exact
Paley path count prices each triangle, and at most nine translations cause
two individually injective triangle labellings to meet. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Triangles
open Finset Sarkozy.Labellings Sarkozy.MiddleCertificates

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Shape (F : Type) := Sigma (fun _ : F => F)

def out (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  univ.filter (fun d => quadraticChar F (d-0) = 1)

def paths (d : F) : Finset F :=
  univ.filter (fun e => quadraticChar F (e-d) = 1 ∧ quadraticChar F (0-e) = 1)

def shapes (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (Shape F) :=
  (out F).sigma paths

private theorem edge_ne {x y : F} (h : quadraticChar F (y-x) = 1) : x ≠ y := by
  rintro rfl
  simp at h

theorem shape_count (hodd : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    8 * ((shapes F).card : ℤ) = (Fintype.card F-1:ℤ)*(Fintype.card F+1) := by
  have hcount (d : F) (hd : d ∈ out F) : 4 * ((paths d).card : ℤ) = Fintype.card F+1 := by
    have h := (mem_filter.mp hd).2
    have hr := (TraceMixing.paley_tournament h3 (edge_ne h)).mp h
    simpa only [paths,ite_eq_right hr,mul_zero,sub_zero] using TraceMixing.card_path hodd h3 (edge_ne h).symm
  have hc : 2 * ((out F).card : ℤ) = Fintype.card F - 1 := TraceMixing.card_out hodd (0:F)
  unfold shapes
  rw [card_sigma,Nat.cast_sum]
  calc
    8 * ∑ d ∈ out F, ((paths d).card : ℤ) = 2 * ∑ d ∈ out F, 4 * ((paths d).card : ℤ) := by rw [← mul_sum]; ring
    _ = 2 * ((out F).card * (Fintype.card F+1:ℤ)) := by rw [sum_congr rfl hcount,sum_const,nsmul_eq_mul]
    _ = _ := by rw [← mul_assoc,hc]

private def offsets (s : Shape F) : Fin 3 → F := ![0,s.1,s.2]

private theorem shape_edges {s : Shape F} (hs : s ∈ shapes F) (i : Fin 3) :
    quadraticChar F (offsets s (i+1)-offsets s i) = 1 := by
  have h := mem_sigma.mp hs
  have h₀ := (mem_filter.mp h.1).2
  have h₁ := (mem_filter.mp h.2).2
  fin_cases i
  · exact h₀
  · exact h₁.1
  · exact h₁.2

private theorem offset_inj {s : Shape F} (hs : s ∈ shapes F) : Function.Injective (offsets s) := by
  have h₀ := edge_ne (shape_edges hs 0)
  have h₁ := edge_ne (shape_edges hs 1)
  have h₂ := edge_ne (shape_edges hs 2)
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | exact fun _ => rfl
  | exact fun h => False.elim (h₀ h)
  | exact fun h => False.elim (h₁ h) | exact fun h => False.elim (h₂ h)
  | exact fun h => False.elim (h₀ h.symm) | exact fun h => False.elim (h₁ h.symm)
  | exact fun h => False.elim (h₂ h.symm)

private def badShifts (s t : Shape F) : Finset F :=
  (univ : Finset (Fin 3 × Fin 3)).image (fun ij => offsets s ij.1 - offsets t ij.2)

omit [Fintype F] in
private theorem badShifts_card (s t : Shape F) : (badShifts s t).card ≤ 9 :=
  card_image_le.trans (show (univ : Finset (Fin 3 × Fin 3)).card ≤ 9 by decide +kernel)

private def slots (bi : Bool × Fin 3) : ZMod 6 × Fin 1 :=
  (if bi.1 then ![1,5,3] bi.2 else ![0,2,4] bi.2,0)

private noncomputable def slotsEquiv : (Bool × Fin 3) ≃ (ZMod 6 × Fin 1) :=
  Equiv.ofBijective slots (by decide +kernel)

private theorem slot_edge : ∀ i j : Bool × Fin 3,
    (slots i,slots j) ∈ (recordGraph (Fin 1)).E ↔ i.1=j.1 ∧ j.2=i.2+1 := by
  decide +kernel

private abbrev Datum (F : Type) := Sigma (fun _ : Shape F × Shape F => F × F)

private def dataSet : Finset (Datum F) :=
  (shapes F ×ˢ shapes F).sigma fun st => univ ×ˢ (univ \ badShifts st.1 st.2)

private def readLabel (d : Datum F) (i : Bool × Fin 3) : F :=
  d.2.1 + (if i.1 then d.2.2 + offsets d.1.2 i.2 else offsets d.1.1 i.2)

private noncomputable def label (d : Datum F) (v : ZMod 6 × Fin 1) : F := readLabel d (slotsEquiv.symm v)

omit [Fintype F] [DecidableEq F] in
private theorem label_slot (d : Datum F) (i : Bool × Fin 3) : label d (slots i) = readLabel d i :=
  congrArg (readLabel d) (slotsEquiv.symm_apply_apply i)

omit [Fintype F] [DecidableEq F] in
private theorem label_injective : Function.Injective (label (F:=F)) := by
  rintro ⟨⟨⟨d,e⟩,⟨f,g⟩⟩,a,k⟩ ⟨⟨⟨d',e'⟩,⟨f',g'⟩⟩,a',k'⟩ hh
  have H (b : Bool) (i : Fin 3) := congrFun hh (slots (b,i))
  simp only [label_slot,readLabel,offsets] at H
  have ha := H false 0
  simp at ha
  subst a'
  have hk := H true 0
  simp at hk
  subst k'
  have hd := H false 1
  have he := H false 2
  have hf := H true 1
  have hg := H true 2
  simp at hd he hf hg
  subst d'; subst e'; subst f'; subst g'
  rfl

private theorem label_valid {d : Datum F} (hd : d ∈ dataSet) : label d ∈ injLabellings F (recordGraph (Fin 1)) := by
  have hs := mem_product.mp (mem_sigma.mp hd).1
  have hk := (mem_sdiff.mp (mem_product.mp (mem_sigma.mp hd).2).2).2
  have distinct (i j : Fin 3) : offsets d.1.1 i ≠ d.2.2 + offsets d.1.2 j := by
    intro he
    apply hk
    exact mem_image.mpr ⟨(i,j),mem_univ _,by simp only []; rw [he]; ring⟩
  rw [mem_injLabellings_iff_feasible]
  constructor
  · intro a _ w _ hab
    obtain ⟨⟨b,i⟩,rfl⟩ := slotsEquiv.surjective a
    obtain ⟨⟨c,j⟩,rfl⟩ := slotsEquiv.surjective w
    change label d (slots _) = label d (slots _) at hab
    rw [label_slot,label_slot] at hab
    cases b <;> cases c <;> simp only [readLabel,Bool.false_eq_true,↓reduceIte,add_right_inj] at hab
    · rw [offset_inj hs.1 hab]
    · exact False.elim (distinct i j hab)
    · exact False.elim (distinct j i hab.symm)
    · rw [offset_inj hs.2 hab]
  · rintro ⟨a,b⟩ he _ _
    obtain ⟨⟨s,i⟩,rfl⟩ := slotsEquiv.surjective a
    obtain ⟨⟨t,j⟩,rfl⟩ := slotsEquiv.surjective b
    obtain ⟨rfl,rfl⟩ := (slot_edge _ _).mp he
    change quadraticChar F (label d (slots _) - label d (slots _)) = 1
    rw [label_slot,label_slot]
    have cancel (x y z : F) : x+y-(x+z) = y-z := by ring
    cases s <;> simp only [readLabel,Bool.false_eq_true,↓reduceIte,cancel]
    · exact shape_edges hs.1 i
    · exact shape_edges hs.2 i

set_option maxHeartbeats 600000 in
theorem full_count_lower :
    (shapes F).card^2 * Fintype.card F * (Fintype.card F - 9) ≤ (injLabellings F (recordGraph (Fin 1))).card := by
  apply le_trans _ (card_le_card_of_injOn label (fun _ => label_valid) label_injective.injOn)
  rw [dataSet,card_sigma]
  calc
    _ = ∑ _st ∈ shapes F ×ˢ shapes F, Fintype.card F * (Fintype.card F-9) := by
      simp [card_product,pow_two,Nat.mul_assoc]
    _ ≤ _ := sum_le_sum fun st _ => by
      rw [card_product,card_univ,card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (badShifts_card _ _) _)

private noncomputable def halfCode (x : Half → F) : F × F × F := (x (v 0), x (v 2)-x (v 0), x (v 1))

private theorem half_size :
    (injLabellings F cut.halfGraph).card ≤ Fintype.card F * ((out F).card * Fintype.card F) := by
  have hE : (v 0,v 2) ∈ cut.halfGraph.E := by decide +kernel
  have hcodes : Set.MapsTo halfCode (↑(injLabellings F cut.halfGraph))
      (↑((univ : Finset F) ×ˢ (out F ×ˢ (univ : Finset F))) : Set (F × F × F)) := by
    intro x hx
    have h := ((mem_injLabellings_iff_feasible _ _).mp hx).2 _ hE (mem_univ _) (mem_univ _)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa only [halfCode,sub_zero] using h⟩,mem_univ _⟩⟩
  have hinj : Function.Injective (halfCode (F:=F)) := by
    intro x y he
    have hh : x (v 0) = y (v 0) ∧ x (v 2)-x (v 0) = y (v 2)-y (v 0) ∧ x (v 1) = y (v 1) := by
      simpa [halfCode] using he
    funext u
    obtain ⟨i,rfl⟩ := MiddlePrimeInputs.halfAt10_bij.surjective u
    change x (v i) = y (v i)
    fin_cases i
    · exact hh.1
    · exact hh.2.2
    · change x (v 2) = y (v 2)
      simpa only [hh.1,sub_left_inj] using hh.2.1
  simpa only [card_product,card_univ] using card_le_card_of_injOn halfCode hcodes hinj.injOn

/-- The half and full support sizes needed for the pointwise density
and the cut normalizer. -/
theorem physical_counts {p : ℕ} [Fact p.Prime] (hp : 9 ≤ p) (h3 : p%4=3) :
    ((injLabellings (ZMod p) cut.halfGraph).card : ℝ) ≤ (p:ℝ)^2*(p-1)/2 ∧
    (((p:ℝ)-1)*(p+1)/8)^2 * p * (p-9) ≤ (injLabellings (ZMod p) cut.G).card := by
  have hodd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hthree : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have hs : 8 * ((shapes (ZMod p)).card : ℝ) = (p-1:ℝ)*(p+1) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (shape_count hodd hthree)
    push_cast [ZMod.card] at h
    exact h
  have ho : 2 * ((out (ZMod p)).card : ℝ) = (p-1:ℝ) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (TraceMixing.card_out hodd (0:ZMod p))
    push_cast [ZMod.card] at h
    exact h
  have hH := half_size (F:=ZMod p)
  rw [ZMod.card] at hH
  have hH' : ((injLabellings (ZMod p) cut.halfGraph).card : ℝ) ≤ p*(((out (ZMod p)).card : ℝ)*p) := by
    exact_mod_cast hH
  have hF := full_count_lower (F:=ZMod p)
  rw [ZMod.card] at hF
  have hF' : ((shapes (ZMod p)).card : ℝ)^2 * p * (p-9:ℝ) ≤ (injLabellings (ZMod p) cut.G).card := by
    norm_cast
  rw [show ((out (ZMod p)).card:ℝ) = (p-1:ℝ)/2 by linarith] at hH'
  rw [show ((shapes (ZMod p)).card:ℝ) = (p-1:ℝ)*(p+1)/8 by linarith] at hF'
  exact ⟨hH'.trans_eq (by ring), hF'⟩

/-- Lower bound on the actual scaled L10 normalizing constant on every
class-three prime in the selected middle range. The exact Paley counts
and the disjointness estimate suffice. -/
theorem physical_normalizer {p : ℕ} [Fact p.Prime] (hp : 9 ≤ p) (h3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    1 - 9/(p:ℝ) ≤ SpectralD.Cx.Z0 cut hne := by
  obtain ⟨hH',hF'⟩ := physical_counts hp h3
  have hpos : (0:ℝ) < (injLabellings (ZMod p) cut.halfGraph).card :=
    Nat.cast_pos.mpr (card_pos.mpr (cut.half_nonempty hne))
  have hpR : (9:ℝ) ≤ p := by exact_mod_cast hp
  have hpf : (0:ℝ) < p := by linarith
  have hsq := pow_le_pow_left₀ hpos.le hH' 2
  have h1 : 0 ≤ 1 - 9/(p:ℝ) := by rw [sub_nonneg,div_le_iff₀ hpf]; linarith
  have hn : (1 - 9/(p:ℝ)) * ((p:ℝ)^2*(p-1)/2)^2 ≤
       16 * ((((p:ℝ)-1)*(p+1)/8)^2 * p * (p-9)) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpR)
      (mul_nonneg (sq_nonneg ((p:ℝ)-1)) (show 0 ≤ 2*(p:ℝ)+1 by linarith))]
  unfold SpectralD.Cx.Z0
  rw [show cut.crossPairs.card = 4 by decide +kernel,cut.cutZ_eq]
  norm_num only [Nat.reducePow, OfNat.ofNat]
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hpos)]
  exact (mul_le_mul_of_nonneg_left hsq h1).trans (hn.trans (mul_le_mul_of_nonneg_left hF' (by norm_num)))

end Sarkozy.RecordInduction.MiddleRoot.L10.Triangles
