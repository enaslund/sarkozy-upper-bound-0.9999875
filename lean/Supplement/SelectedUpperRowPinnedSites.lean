module

public import Supplement.SelectedUpperRowLayerMiddleCells
public import Sarkozy.JointRows.RawIndicator

/-! A conditional exterior row is a strict pin box. Its roots consist of
the fixed middle pins and all signed neighbours in the observed outer row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.PinnedSites
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws

variable {p : ℕ} [Fact p.Prime]
abbrev SignN (n : ℕ) := Fin n→Fin n→ℤ
abbrev PinsN (n p : ℕ) := Fin n→ZMod p→ℤ
variable {n : ℕ}

def extra (x : (Fin n→ZMod p)) (s : SignN n) (j : Fin n) (v : ZMod p) :=
  ∑ i, if x i=v then s i j else 0

def fixed (M : Finset (ZMod p)) (x : (Fin n→ZMod p)) := M ∪ univ.image x

def augmented (M : Finset (ZMod p)) (pin : PinsN n p) (x : (Fin n→ZMod p)) (s : SignN n) (j : Fin n) (v : ZMod p) : ℤ :=
  if v∈M then pin j v else extra x s j v

omit [Fact p.Prime] in
theorem extra_at (x : (Fin n→ZMod p)) (hi : Function.Injective x) (s : SignN n) (i j : Fin n) :
    extra x s j (x i)=s i j := by simp [extra,hi.eq_iff]

omit [Fact p.Prime] in
theorem extra_off (x : (Fin n→ZMod p)) (s : SignN n) (j : Fin n) {v : ZMod p} (h : v∉univ.image x) :
    extra x s j v=0 := by
  unfold extra
  exact sum_eq_zero fun i _=>ite_eq_right (fun e : x i=v=>h (e ▸ mem_image_of_mem _ (mem_univ i)))

variable {M : Finset (ZMod p)} {pin : PinsN n p} {x : (Fin n→ZMod p)}

theorem augmented_signs (hx : x∈pinLab M pin) (hpin : ∀ j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1)
    (s : SignN n) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (j : Fin n) (v : ZMod p) :
    augmented M pin x s j v=0 ∨ augmented M pin x s j v=1 ∨ augmented M pin x s j v= -1 := by
  by_cases hM : v∈M
  · simpa [augmented,hM] using hpin j v
  by_cases hv : v∈univ.image x
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simpa [augmented,hM,extra_at x (mem_pinLab.mp hx).1] using hs i j
  · exact Or.inl (by simp [augmented,hM,extra_off _ _ _ hv])

omit [Fact p.Prime] in
theorem augmented_mem (s : SignN n) (j : Fin n) (v : ZMod p) (h : augmented M pin x s j v≠0) : v∈fixed M x := by
  by_contra n
  obtain ⟨m,q⟩ := (not_or.mp fun e=>n (mem_union.mpr e))
  exact h (by simp [augmented,m,extra_off _ _ _ q])

theorem count (hx : x∈pinLab M pin) (hm : ∀ j v,pin j v≠0 → v∈M) (s : SignN n) (j : Fin n) :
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

theorem mem (hx : x∈pinLab M pin) (hm : ∀ j v,pin j v≠0 → v∈M) (s : SignN n) (y : (Fin n→ZMod p)) :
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

theorem graded {n : ℕ} (W : WeilBound (ZMod p)) (B : Finset (ZMod p)) (pin : PinsN n p)
    (hs : ∀j v,pin j v=0 ∨ pin j v=1 ∨ pin j v= -1) (hm : ∀ j v,pin j v≠0→v∈B) (j : Fin n) :
    let d := pinCount pin j
    |(2:ℝ)^d*((pinAllowed B pin j).card:ℝ)-p| ≤ gradedA d*√(p:ℝ)+gradedB d+2^d*B.card := by
  let q : Fin 6→ZMod p→ℤ := fun _=>pin j
  exact LayerFold.Middle.graded W B q (fun _=>hs j) (fun _=>hm j) 0

theorem row_count {n : ℕ} (M : Finset (ZMod p)) (pin : PinsN n p) (hm : ∀ i v,pin i v≠0→v∈M)
    (s : SignN n) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (μ : FiniteLaw ((Fin n→ZMod p)))
    (wt : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0)
    (x : (Fin n→ZMod p)) (hx : x∈pinLab M pin) :
    kone μ (Coll.rawKer s) x = (2:ℝ)^(Coll.pairSet s).card *
      ((pinLab (fixed M x) (augmented M pin x s)).card:ℝ)/(pinLab M pin).card := by
  classical
  change μ.expect (fun y=>Coll.rawKer s x y)=_
  simp_rw [Coll.rawKer_indicator s hs]
  rw [Coll.uniform_indicator_sum _ _ wt]
  have eq : ((pinLab M pin).filter (Coll.Compatible s x)) = pinLab (fixed M x) (augmented M pin x s) := by
    ext y; rw [mem_filter,mem hx hm]
  rw [eq]
  ring

theorem compatible_swap {n : ℕ} (s : SignN n) (x y : (Fin n→ZMod p)) :
    Coll.Compatible (pinSwap s) y x ↔ Coll.Compatible s x y := by
  constructor
  · rintro ⟨dis,sgn⟩
    refine ⟨fun i j h=>dis j i h.symm,?_⟩
    rintro ⟨i,j⟩ he
    have m : (j,i)∈Coll.pairSet (pinSwap s) := mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr (mem_filter.mp he).2⟩
    have H := sgn (j,i) m
    change quadraticChar (ZMod p) ((-(s i j):ℤ)*(x i-y j))=1 at H
    have eq : ((-(s i j):ℤ):ZMod p)*(x i-y j)=(s i j:ZMod p)*(y j-x i) := by push_cast;ring
    rwa [eq] at H
  · rintro ⟨dis,sgn⟩
    refine ⟨fun i j h=>dis j i h.symm,?_⟩
    rintro ⟨i,j⟩ he
    have m : (j,i)∈Coll.pairSet s := mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp he).2 (by simp [pinSwap,h])⟩
    have H := sgn (j,i) m
    change quadraticChar (ZMod p) ((-(s j i):ℤ)*(x j-y i))=1
    have eq : ((-(s j i):ℤ):ZMod p)*(x j-y i)=(s j i:ZMod p)*(y i-x j) := by push_cast;ring
    rwa [eq]

theorem expectation {Z : Type*} [Fintype Z] {μ : FiniteLaw (Z)} {K : Z→Z→ℝ} {q : ℝ}
    {P : FiniteLaw (Z × Z)} (q0 : 0<q)
    (h : ∀x y,μ.weight x*μ.weight y*K x y=q*P.weight (x,y)) :
    RowsA.mass μ K=q ∧ ∀ f g,kf μ K f g/RowsA.mass μ K=P.expect (fun z=>f z.1*g z.2) := by
  have form (f g : Z→ℝ) : kf μ K f g=q*P.expect (fun z=>f z.1*g z.2) := by
    unfold kf FiniteLaw.expect
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    calc
      _ = (μ.weight x*μ.weight y*K x y)*(f x*g y) := by ring
      _ = _ := by rw [h]; ring
  have mass : RowsA.mass μ K=q := by
    simpa only [RowsA.mass,FiniteLaw.expect_const,mul_one] using form (fun _=>1) (fun _=>1)
  exact ⟨mass,fun f g=>by rw [form,mass,mul_div_cancel_left₀ _ q0.ne']⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.PinnedSites
