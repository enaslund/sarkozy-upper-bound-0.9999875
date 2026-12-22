module

public import Supplement.SelectedMiddleRootTiltTriangleEstimates

/-! Recover the directed-triangle energies after pinning two coordinates
in each component, as in (L3). Only oriented pin pairs enter the count. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Pinned
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering
open Passive
variable {p : ℕ} [Fact p.Prime]

abbrev Arc (p : ℕ) [Fact p.Prime] := ZMod p × (L10.Triangles.out (ZMod p) : Type)
abbrev Pins (p : ℕ) [Fact p.Prime] := Arc p × Arc p

/-- The two pinned cyclically consecutive labels are o and o+d with χ(d)=1. -/
def unpack (i : Fin 3) (s : Arc p) (a : ZMod p) : T p :=
  fun k => if k=i then a else if k=i+1 then s.1 else s.1+s.2.val

theorem unpack_self (i : Fin 3) (s : Arc p) (a : ZMod p) : unpack i s a i=a := by simp [unpack]
theorem unpack_next (i : Fin 3) (s : Arc p) (a : ZMod p) : unpack i s a (i+1)=s.1 := by
  simp [unpack,(by decide +kernel : ∀ i : Fin 3, i+1≠i) i]
theorem unpack_last (i : Fin 3) (s : Arc p) (a : ZMod p) : unpack i s a (i+2)=s.1+s.2.val := by
  simp [unpack,(by decide +kernel : ∀ i : Fin 3,i+2≠i) i,(by decide +kernel : ∀ i : Fin 3,i+2≠i+1) i]

theorem unpack_other (i k : Fin 3) (h : k≠i) (s : Arc p) (a b : ZMod p) :
    unpack i s a k=unpack i s b k := by simp only [unpack,h,↓reduceIte]

def pack (i j : Fin 3) (v : Pins p × (ZMod p×ZMod p)) : TT p :=
  (unpack i v.1.1 v.2.1, unpack j v.1.2 v.2.2)

private theorem unique_pin (i : Fin 3) {s t : Arc p} {a b : ZMod p} (h : unpack i s a=unpack i t b) :
    s=t ∧ a=b := by
  have hs := congrFun h (i+1)
  have hd := congrFun h (i+2)
  have hp := congrFun h i
  simp only [unpack_self,unpack_next,unpack_last] at hs hd hp
  exact ⟨Prod.ext hs (Subtype.ext (add_left_cancel (hs ▸ hd))),hp⟩

private theorem unique (i j : Fin 3) : Function.Injective (pack (p:=p) i j) := by
  intro x y h
  have h₁ := unique_pin i (congrArg Prod.fst h)
  have h₂ := unique_pin j (congrArg Prod.snd h)
  exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)

private theorem representation (i : Fin 3) (x : T p) (hx : x ∈ injLabellings (ZMod p) triangle) :
    ∃ s : Arc p, unpack i s (x i)=x := by
  have hin := (mem_injLabellings_iff_feasible _ _).1 hx
  have edge : (i+1,i+2)∈triangle.E :=
    mem_filter.mpr ⟨mem_univ _,(by decide +kernel : ∀ i : Fin 3, i+2=i+1+1) i⟩
  have h := hin.2 (i+1,i+2) edge (mem_univ _) (mem_univ _)
  let d := x (i+2)-x (i+1)
  have hd : d∈L10.Triangles.out (ZMod p) := mem_filter.mpr ⟨mem_univ _,(congrArg (quadraticChar (ZMod p)) (sub_zero d)).trans h⟩
  let s : Arc p := (x (i+1),⟨d,hd⟩)
  refine ⟨s,funext fun k => ?_⟩
  rcases (by decide +kernel : ∀ i k : Fin 3,k=i ∨ k=i+1 ∨ k=i+2) i k with e|e|e
  · rw [e,unpack_self]
  · rw [e,unpack_next]
  · rw [e,unpack_last]; change x (i+1)+(x (i+2)-x (i+1))=x (i+2); ring

private theorem support (i j : Fin 3) (hn : (injLabellings (ZMod p) triangle).Nonempty) (x : TT p)
    (hx : ((graphLaw triangle hn).product (graphLaw triangle hn)).weight x≠0) :
    x ∈ univ.image (pack i j) := by
  let t := graphLaw triangle hn
  change t.weight x.1*t.weight x.2≠0 at hx
  have valid (z : T p) (hz : t.weight z≠0) : z∈injLabellings (ZMod p) triangle := by
    by_contra h; exact hz (ite_eq_right h)
  obtain ⟨a,ha⟩ := representation i x.1 (valid _ (mul_ne_zero_iff.mp hx).1)
  obtain ⟨b,hb⟩ := representation j x.2 (valid _ (mul_ne_zero_iff.mp hx).2)
  exact mem_image.mpr ⟨((a,b),(x.1 i,x.2 j)),mem_univ _,Prod.ext ha hb⟩

private theorem expect_pack (i j : Fin 3) (hn : (injLabellings (ZMod p) triangle).Nonempty) (f : TT p → ℝ) :
    let t := graphLaw triangle hn
    let ν := t.product t
    ν.expect f = ∑ z,ν.weight (pack i j z)*f (pack i j z) := by
  let t := graphLaw triangle hn
  let ν := t.product t
  change ∑ x,ν.weight x*f x=_
  rw [←sum_image (f:=fun x => ν.weight x*f x) (unique i j).injOn]
  symm; apply sum_subset (subset_univ _)
  intro x _ h
  rw [show ν.weight x=0 from by by_contra hz; exact h (support i j hn x hz),zero_mul]

private theorem energy (i j : Fin 3) (hn : (injLabellings (ZMod p) triangle).Nonempty) (f : TT p → ℝ) :
    let T₀ : ℝ := (injLabellings (ZMod p) triangle).card
    let t := graphLaw triangle hn
    let ν := t.product t
    Real.sqrt (∑ z,(ν.weight (pack i j z)*f (pack i j z))^2)= (1/T₀)*nrm ν f := by
  let T₀ : ℝ := (injLabellings (ZMod p) triangle).card
  have hpos : 0<T₀ := Nat.cast_pos.mpr (card_pos.mpr hn)
  let t := graphLaw triangle hn
  let ν := t.product t
  have e (x : TT p) : ν.weight x^2=(1/T₀)^2*ν.weight x := by
    change ((if x.1∈injLabellings (ZMod p) triangle then 1/T₀ else 0)*
      (if x.2∈injLabellings (ZMod p) triangle then 1/T₀ else 0))^2=_
    dsimp only [ν,t,FiniteLaw.product,graphLaw]
    by_cases h₁ : x.1∈injLabellings (ZMod p) triangle <;> by_cases h₂ : x.2∈injLabellings (ZMod p) triangle <;>
      simp only [h₁,h₂,↓reduceIte,T₀] <;> ring
  change _=(1/T₀)*nrm ν f
  rw [←Real.sqrt_sq (show 0≤1/T₀ by positivity),nrm,ip,←Real.sqrt_mul (sq_nonneg _),expect_pack i j hn,mul_sum]
  apply congrArg Real.sqrt; apply sum_congr rfl;intro v _
  rw [mul_pow,e];ring

/-- Fix all but one input and one output per triangle. If every resulting
two-character matrix costs pC in counting norm, the original product
triangle law costs at most 16 C/p, as used for each pair of masks in (L3). -/
theorem recover (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (a b c d : Fin 3) (K : TT p → TT p → ℝ) {C : ℝ} (hC : 0≤C)
    (h : ∀ s t : Pins p,Influence.OpBound univ univ (fun x y => K (pack a b (s,x)) (pack c d (t,y))) ((p:ℝ)*C))
    (f g : TT p → ℝ) :
    let t := graphLaw triangle hn
    let ν := t.product t
    |kernelForm ν ν K f g|≤16*C*(1/(p:ℝ))*nrm ν f*nrm ν g := by
  let t := graphLaw triangle hn
  let ν := t.product t
  let T₀ : ℝ := (injLabellings (ZMod p) triangle).card
  let Z : ℝ := Fintype.card (Pins p)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT : 0<T₀ := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hZ : 0≤Z := Nat.cast_nonneg _
  let A u v := K (pack a b u) (pack c d v)
  let F u := ν.weight (pack a b u)*f (pack a b u)
  let G v := ν.weight (pack c d v)*g (pack c d v)
  have op := Masks.slice_bound A ((p:ℝ)*C) h
  have s := Spectral.bilinear_of_opBound A (show 0≤Z*((p:ℝ)*C) by positivity) op F G
  have eq : kernelForm ν ν K f g=∑ x,∑ y,F x*A x y*G y := by
    rw [kernelForm_apply,expect_pack a b hn]
    apply sum_congr rfl;intro x _
    rw [expect_pack c d hn,mul_sum,mul_sum]
    exact sum_congr rfl fun y _ => by dsimp only [F,A,G];ring
  have r₁ := energy a b hn f
  have r₂ := energy c d hn g
  change Real.sqrt (∑ x,F x^2)=(1/T₀)*nrm ν f at r₁
  change Real.sqrt (∑ y,G y^2)=(1/T₀)*nrm ν g at r₂
  rw [r₁,r₂] at s
  change |kernelForm ν ν K f g|≤_
  rw [eq]
  have hcard := triangle_card h3
  change 8*T₀=(p:ℝ)*(p-1)*(p+1) at hcard
  have hD : 2*((L10.Triangles.out (ZMod p)).card:ℝ)=(p:ℝ)-1 := by
    have hh := TraceMixing.card_out (show ringChar (ZMod p)≠2 by rw [ZMod.ringChar_zmod_n];omega) (0:ZMod p)
    rw [ZMod.card] at hh; exact_mod_cast hh
  have hZeq : Z=((p:ℝ)*((L10.Triangles.out (ZMod p)).card:ℝ))^2 := by
    simp only [Z,Pins,Arc,Fintype.card_prod,Fintype.card_coe,ZMod.card,Nat.cast_mul,pow_two]
  have paid : Z*(p:ℝ)*(1/T₀)^2≤16*(1/(p:ℝ)) := by
    have h1 : (p:ℝ)*((L10.Triangles.out (ZMod p)).card:ℝ) ≤ 4*T₀/(p:ℝ) := by
      apply (le_div_iff₀ hp).2
      have hcount := congrArg (fun v : ℝ => (p:ℝ)^2*v) hD
      have hp₁ : 1≤(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      nlinarith only [hcard,hcount,mul_nonneg hp.le (sub_nonneg.mpr hp₁)]
    have h₂ := pow_le_pow_left₀ (mul_nonneg hp.le (Nat.cast_nonneg _)) h1 2
    rw [hZeq]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hp.le) (sq_nonneg _)).trans_eq
    field_simp; norm_num
  apply s.trans
  calc
    _ = ((Z*(p:ℝ)*(1/T₀)^2)*C)*nrm ν f*nrm ν g := by ring
    _ ≤ ((16*(1/(p:ℝ)))*C)*nrm ν f*nrm ν g := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paid hC) (nrm_nonneg _ _)) (nrm_nonneg _ _)
    _ = _ := by ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Pinned
