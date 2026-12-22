module

public import Supplement.SelectedUpperRowLayerFoldRaw
public import Sarkozy.JointRows.RawIndicator

/-! A conditional exterior row is a strict pin box. Its roots consist of
the two middle pins and all signed neighbours in the observed outer row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Exterior
open Finset Sarkozy.FiveType Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows

variable {p : ℕ} [Fact p.Prime]
abbrev Sign := Fin 6 → Fin 6 → ℤ
abbrev Pins (p : ℕ) := Fin 6 → ZMod p → ℤ

def extra (x : Flat p) (s : Sign) (j : Fin 6) (v : ZMod p) :=
  ∑ i, if x i=v then s i j else 0

def fixed (M : Finset (ZMod p)) (x : Flat p) := M ∪ univ.image x

def augmented (M : Finset (ZMod p)) (pin : Pins p) (x : Flat p) (s : Sign) (j : Fin 6) (v : ZMod p) : ℤ :=
  if v∈M then pin j v else extra x s j v

omit [Fact p.Prime] in
theorem extra_at (x : Flat p) (hi : Function.Injective x) (s : Sign) (i j : Fin 6) :
    extra x s j (x i)=s i j := by simp [extra,hi.eq_iff]

omit [Fact p.Prime] in
theorem extra_off (x : Flat p) (s : Sign) (j : Fin 6) {v : ZMod p} (h : v∉univ.image x) :
    extra x s j v=0 := by
  unfold extra
  exact sum_eq_zero fun i _=>ite_eq_right (fun e : x i=v=>h (e ▸ mem_image_of_mem _ (mem_univ i)))

variable {M : Finset (ZMod p)} {pin : Pins p} {x : Flat p}

theorem augmented_signs (hx : x∈pinLab M pin) (hpin : ∀ j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1)
    (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (j : Fin 6) (v : ZMod p) :
    augmented M pin x s j v=0 ∨ augmented M pin x s j v=1 ∨ augmented M pin x s j v= -1 := by
  by_cases hM : v∈M
  · simpa [augmented,hM] using hpin j v
  by_cases hv : v∈univ.image x
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simpa [augmented,hM,extra_at x (mem_pinLab.mp hx).1] using hs i j
  · exact Or.inl (by simp [augmented,hM,extra_off _ _ _ hv])

omit [Fact p.Prime] in
theorem augmented_mem (s : Sign) (j : Fin 6) (v : ZMod p) (h : augmented M pin x s j v≠0) : v∈fixed M x := by
  by_contra n
  obtain ⟨m,q⟩ := (not_or.mp fun e=>n (mem_union.mpr e))
  exact h (by simp [augmented,m,extra_off _ _ _ q])

theorem count (hx : x∈pinLab M pin) (hm : ∀ j v,pin j v≠0 → v∈M) (s : Sign) (j : Fin 6) :
    pinCount (augmented M pin x s) j = pinCount pin j + (pinNY s j).card := by
  obtain ⟨inj,out,_⟩ := mem_pinLab_iff.mp hx
  have roots : pinRoots (augmented M pin x s) j = pinRoots pin j ∪ (pinNY s j).image x := by
    ext v
    simp only [pinRoots,mem_union,mem_filter,mem_univ,true_and]
    by_cases m : v∈M
    · have n : v∉(pinNY s j).image x := fun h=>by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact out i m
      simp [m,n,augmented]
    have n : pin j v=0 := by by_contra h; exact m (hm _ _ h)
    by_cases im : v∈univ.image x
    · obtain ⟨i,_,rfl⟩ := mem_image.mp im
      simp [augmented,m,n,extra_at _ inj,Finset.mem_image,inj.eq_iff,pinNY]
    · have no : v∉(pinNY s j).image x := fun h=>im ((image_subset_image (subset_univ _)) h)
      simp [augmented,m,n,no,extra_off _ _ _ im]
  have disj : Disjoint (pinRoots pin j) ((pinNY s j).image x) := by
    rw [Finset.disjoint_left]
    rintro _ hv hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact out i (hm _ _ (mem_filter.mp hv).2)
  unfold pinCount
  rw [roots,card_union_of_disjoint disj,card_image_of_injective _ inj]

omit [Fact p.Prime] in
theorem fixed_card (hM : M.card≤6) (x : Flat p) : (fixed M x).card≤12 := by
  exact card_union_le .. |>.trans (Nat.add_le_add hM (card_image_le.trans (by decide : (univ:Finset (Fin 6)).card≤6)))

theorem mem (hx : x∈pinLab M pin) (hm : ∀ j v,pin j v≠0 → v∈M) (s : Sign) (y : Flat p) :
    y∈pinLab (fixed M x) (augmented M pin x s) ↔ y∈pinLab M pin ∧ Coll.Compatible s x y := by
  obtain ⟨inj,out,_⟩ := mem_pinLab_iff.mp hx
  rw [mem_pinLab_iff,mem_pinLab_iff]
  constructor
  · rintro ⟨iy,avoid,satisfies⟩
    refine ⟨⟨iy,fun j h=>avoid j (mem_union_left _ h),?_⟩,?_,?_⟩
    · intro j v nz
      simpa [augmented,hm _ _ nz] using satisfies j v (by simpa [augmented,hm _ _ nz] using nz)
    · intro i j eq
      exact avoid j (mem_union_right _ (eq ▸ mem_image_of_mem _ (mem_univ i)))
    · intro e he
      have ne : s e.1 e.2≠0 := (mem_filter.mp he).2
      have a : augmented M pin x s e.2 (x e.1)=s e.1 e.2 := by simp [augmented,out,extra_at _ inj]
      simpa only [a] using satisfies e.2 (x e.1) (a ▸ ne)
  · rintro ⟨⟨iy,avoid,ok⟩,disj,links⟩
    refine ⟨iy,?_,?_⟩
    · intro j h
      rcases mem_union.mp h with h|h
      · exact avoid j h
      · obtain ⟨i,_,e⟩ := mem_image.mp h; exact disj i j e
    · intro j v nz
      by_cases m : v∈M
      · simpa [augmented,m] using ok j v (by simpa [augmented,m] using nz)
      have im : v∈univ.image x := by by_contra n; exact nz (by simp [augmented,m,extra_off _ _ _ n])
      obtain ⟨i,_,rfl⟩ := mem_image.mp im
      have a : augmented M pin x s j (x i)=s i j := by simp [augmented,m,extra_at _ inj]
      exact a ▸ links (i,j) (mem_filter.mpr ⟨mem_univ _,a ▸ nz⟩)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Exterior
