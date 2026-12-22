module

public import Supplement.SelectedInertia
public import Supplement.SelectedInverseProjectivity
public import Supplement.SelectedCurveInversion
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Finite

/-! A finite-dimensional interface to the external results in Appendix A.
At each finite point use one geometric tame inertia generator for all
sheaves. Traces are only specified on the open. Restricting or pulling back
may change the representative of a local inertia conjugacy class. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace
open Finset
open scoped TensorProduct

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

structure LocalFibre (p : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  trace : ZMod p → ℂ
  inertia : Module.End ℂ V

noncomputable def kummer (d : K) (A : Finset K) (x : K) : ℂ :=
  (quadraticChar K (d * ∏ a ∈ A, (x-a)) : ℤ)

/-- `realized V B c w F` means that a tame sheaf on the complement of
`B ∪ {∞}` of weight at most `w` has geometric stalk `V`, smooth-point
traces `F.trace`, and inertia action `F.inertia` for the chosen generator at
`c`. The projection in `compactSupport` is the geometric coinvariant
projection, followed by the degree-two identification and a choice of basis
(the Tate twist is geometrically trivial). -/
structure TameTheory (p : ℕ) [Fact p.Prime] where
  realized (V : Type) [AddCommGroup V] [Module ℂ V] :
    Finset (ZMod p) → ZMod p → ℕ → LocalFibre p V → Prop
  /-- Katz–Sarnak §10.1, for a monic split polynomial of positive even
  degree, together with trivial inertia at smooth finite points. -/
  evenFamily (E : Finset (ZMod p)) (c : ZMod p) : Even E.card → 2 ≤ E.card →
    ∃ u, realized (Fin E.card → ℂ) E c 1 ⟨fibreTrace E,u⟩ ∧ IsNilpotent (u-1)
  /-- Restriction of a tame sheaf to a smaller open. -/
  restrict {V : Type} [AddCommGroup V] [Module ℂ V] {B D : Finset (ZMod p)} {c w F} :
    B ⊆ D → realized V B c w F → realized V D c w F
  /-- Pullback along a projective linear change of coordinates, followed
  by restriction. The point c has finite image. An isomorphism transports
  unipotent local inertia to unipotent local inertia. -/
  inverseImage {V : Type} [AddCommGroup V] [Module ℂ V] {B D : Finset (ZMod p)} {c w}
      {F : LocalFibre p V} (g : DLK.PlaneAut p) (k : ZMod p → ZMod p) :
      (∀ x ∉ D, DLK.projectiveLinearAction p g (some x) = some (k x) ∧ k x ∉ B) →
      DLK.projectiveLinearAction p g (some c) = some (k c) →
      realized V B (k c) w F → IsNilpotent (F.inertia-1) →
      ∃ u, realized V D c w ⟨fun x => F.trace (k x),u⟩ ∧ IsNilpotent (u-1)
  /-- Tensor products, with the two actions evaluated on the same element. -/
  tensor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      {B c i j} {F : LocalFibre p V} {G : LocalFibre p W} :
    realized V B c i F → realized W B c j G →
    realized (V ⊗[ℂ] W) B c (i+j) ⟨fun x => F.trace x * G.trace x,TensorProduct.map F.inertia G.inertia⟩
  /-- Tensor with the quadratic Kummer sheaf of d times a product of
  distinct linear factors. Its local generator is negative at a simple root. -/
  quadraticTwist {V : Type} [AddCommGroup V] [Module ℂ V] {B c w} {F : LocalFibre p V}
      (d : ZMod p) (A : Finset (ZMod p)) : d ≠ 0 → A.Nonempty → A ⊆ B → realized V B c w F →
      realized V B c w ⟨fun x => kummer d A x * F.trace x,if c ∈ A then -F.inertia else F.inertia⟩
  /-- Pointwise purity or mixedness on the smooth open, in the fixed
  complex embedding. Frobenius is allowed nontrivial Jordan blocks. -/
  pointWeights {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {B c w} {F : LocalFibre p V} : realized V B c w F → ∀ x ∉ B,
      ∃ M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ,
        F.trace x = M.trace ∧ ∀ z ∈ M.charpoly.roots, ‖z‖ ≤ Real.sqrt p ^ w
  /-- Tame GOS, Grothendieck–Lefschetz, cohomology of open curves, and
  Deligne's bound on the weights of compactly supported cohomology. -/
  compactSupport {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {B c w} {F : LocalFibre p V} : B.Nonempty → realized V B c w F →
      ∃ top, Nonempty (CurveTrace B (Module.finrank ℂ V) top (Real.sqrt p ^ (w+1)) F.trace) ∧
        ∃ q : V →ₗ[ℂ] (Fin top → ℂ), Function.Surjective q ∧ ∀ x, q (F.inertia x) = q x

/-- Only smooth-point traces enter the Lefschetz sum. -/
def CurveTrace.onSmooth {B : Finset K} {r t : ℕ} {R : ℝ} {f g : K → ℂ}
    (H : CurveTrace B r t R f) (h : ∀ x ∉ B, f x = g x) : CurveTrace B r t R g :=
  { H with lefschetz := (sum_congr rfl fun x hx => (h x (mem_compl.mp hx)).symm).trans H.lefschetz }

private theorem even_family_data (D : TameTheory p) {S B : Finset K} {a c : K}
    (hSB : S ⊆ B) (hs : 2 ≤ S.card) (ha : a ∈ S) (hc : c ≠ a) :
    ∃ u, D.realized (Fin (evenRoots S a).card → ℂ) B c 1 ⟨evenSource S a,u⟩ ∧ IsNilpotent (u-1) := by
  by_cases ho : Odd S.card
  · have roots : evenRoots S a = invertedRoots S a := by simp [evenRoots,ho]
    have traceEq : evenSource S a = fun x => (quadraticChar K ((a-x)*∏ b ∈ S.erase a, (a-b)) : ℂ) *
        fibreTrace (invertedRoots S a) (x-a)⁻¹ := by funext x; simp [evenSource,ho,roots]
    rw [traceEq,roots]
    have hcE := invertedRoots_card ha
    obtain ⟨k,hk⟩ := ho
    have he : Even (invertedRoots S a).card := ⟨k,by omega⟩
    obtain ⟨u,hu,hn⟩ := D.evenFamily (invertedRoots S a) (c-a)⁻¹ he (by omega)
    obtain ⟨v,hv,hvn⟩ := D.inverseImage (D := B) (DLK.reciprocalMatrix a) (fun x => (x-a)⁻¹)
      (fun x hx => ⟨DLK.reciprocal_finite (fun e => hx (e ▸ hSB ha)),
        inverted_smooth (fun hh => hx (hSB hh))⟩)
      (DLK.reciprocal_finite hc) hu hn
    let d := ∏ b ∈ S.erase a, (a-b)
    have hd : d ≠ 0 := prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (ne_of_mem_erase hb).symm
    have ht := D.quadraticTwist (-d) {a} (neg_ne_zero.mpr hd) (singleton_nonempty a) (singleton_subset_iff.mpr (hSB ha)) hv
    have hkummer (x : K) : kummer (-d) {a} x = (quadraticChar K ((a-x)*d) : ℂ) := by
      simp only [kummer,prod_singleton]
      apply congrArg (fun y : K => (quadraticChar K y : ℂ))
      calc
        (-d) * (x-a) = -(d * (x-a)) := neg_mul d _
        _ = -((x-a)*d) := congrArg Neg.neg (mul_comm d _)
        _ = (a-x)*d := by rw [← neg_mul,neg_sub]
    simp only [hkummer,mem_singleton,hc,↓reduceIte] at ht
    exact ⟨v,ht,hvn⟩
  · have roots : evenRoots S a = S := by simp [evenRoots,ho]
    have traceEq : evenSource S a = fibreTrace S := by funext x; simp [evenSource,ho,roots]
    rw [traceEq,roots]
    obtain ⟨u,hu,hn⟩ := D.evenFamily S c ((Nat.even_or_odd _).resolve_right ho) hs
    exact ⟨u,D.restrict hSB hu,hn⟩

private theorem twisted_cohomology (D : TameTheory p) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {B A : Finset K} {c w} {F : LocalFibre p V}
    (hAB : A ⊆ B) (hc : c ∈ A) (hF : D.realized V B c w F) (hn : IsNilpotent (F.inertia-1)) :
    Nonempty (CurveTrace B (Module.finrank ℂ V) 0 (Real.sqrt p ^ (w+1))
      (fun x => kummer 1 A x * F.trace x)) := by
  have ht := D.quadraticTwist 1 A one_ne_zero ⟨c,hc⟩ hAB hF
  obtain ⟨t,⟨C⟩,q,hq,hi⟩ := D.compactSupport ⟨c,hAB hc⟩ ht
  have zero : t = 0 := top_zero_of_inertia _ hn q hq (fun x => by
    have h := hi x
    simpa only [ite_eq_left hc,LinearMap.neg_apply,map_neg,neg_eq_iff_eq_neg] using h)
  subst t
  exact ⟨C⟩

theorem TameTheory.first (D : TameTheory p) (hp : p ≠ 2) {S A : Finset K} (hs : 2 ≤ S.card)
    (ha : A.Nonempty) : OpenFirst S A := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨a,has,hac⟩ := S.exists_mem_ne hs c
  obtain ⟨u,hu,hn⟩ := even_family_data D (B := S ∪ A) subset_union_left hs has hac.symm
  obtain ⟨C⟩ := twisted_cohomology D subset_union_right hc hu hn
  have C' := C.onSmooth (g := firstLocal S A) (fun x hx => by
    have hsmooth : x ∉ S := fun hxS => hx (mem_union_left _ hxS)
    simp only [one_mul,kummer,evenSource_eq hp has hsmooth,fibreTrace,fibre_trace hp,
      chiA,firstLocal,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring)
  apply openFirst_of_curve _ rfl
  simpa [evenRoots_rank has,Real.sq_sqrt (Nat.cast_nonneg p)] using C'

theorem TameTheory.second (D : TameTheory p) (hp : p ≠ 2) {S T A : Finset K}
    (hs : 2 ≤ S.card) (ht : 2 ≤ T.card) (ha : A.Nonempty) : OpenSecond S T A := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨a,has,hac⟩ := S.exists_mem_ne hs c
  obtain ⟨b,hbt,hbc⟩ := T.exists_mem_ne ht c
  obtain ⟨u,hu,hn⟩ := even_family_data D (B := S ∪ T ∪ A) (subset_union_left.trans subset_union_left) hs has hac.symm
  obtain ⟨v,hv,hv'⟩ := even_family_data D (B := S ∪ T ∪ A) (subset_union_right.trans subset_union_left) ht hbt hbc.symm
  obtain ⟨C⟩ := twisted_cohomology D subset_union_right hc (D.tensor hu hv) (tensor_unipotent u v hn hv')
  have C' := C.onSmooth (g := secondLocal S T A) (fun x hx => by
    have hsmooth : x ∉ S := fun hxS => hx (mem_union_left _ (mem_union_left _ hxS))
    have tsmooth : x ∉ T := fun hxT => hx (mem_union_left _ (mem_union_right _ hxT))
    simp only [kummer,one_mul,evenSource_eq hp has hsmooth,evenSource_eq hp hbt tsmooth,
      fibreTrace,fibre_trace hp,secondLocal,chiA,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_intCast,Complex.ofReal_neg]
    ring)
  apply openSecond_of_curve _ rfl
  have radius : Real.sqrt (p : ℝ) ^ (1+1+1) = (p : ℝ) * Real.sqrt p := by
    rw [show 1+1+1=2+1 by decide,pow_succ,Real.sq_sqrt (Nat.cast_nonneg p)]
  simpa [Module.finrank_tensorProduct,evenRoots_rank has,evenRoots_rank hbt,radius] using C'

/-- The external curve formalism at every odd prime, independently of the
normalization and size thresholds used in the residual moment estimates. -/
def LiteratureCurves : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nonempty (TameTheory p)

/-- The same weight-one family also supplies the odd-degree Weil bound.
Remove one root and use its coordinate as the moving parameter. -/
theorem LiteratureCurves.toNormalizedWeil (D : LiteratureCurves) : NormalizedOddDegreeWeil := by
  intro p hp hp2 S h0 _ _ ho hs _
  obtain ⟨C⟩ := D p hp2
  let E := S.erase 0
  have he : E.card = S.card - 1 := card_erase_of_mem h0
  obtain ⟨k,hk⟩ := ho
  have hev : Even E.card := ⟨k,by omega⟩
  obtain ⟨u,hu,_⟩ := C.evenFamily E 0 hev (by omega)
  have hzero : (0 : ZMod p) ∉ E := by simp [E]
  obtain ⟨M,hM,hm⟩ := C.pointWeights hu 0 hzero
  have tr := fibreTrace_smooth hp2 hzero
  rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev),sub_zero,show insert 0 E = S from insert_erase h0] at tr
  change fibreTrace E 0 = M.trace at hM
  have H := norm_trace_le_of_weights M _ hm
  rw [← hM,tr,norm_neg] at H
  have hr : (E.card : ℝ) = S.card - 1 := by rw [he,Nat.cast_sub (by omega)]; norm_num
  simpa [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,hr] using H

theorem LiteratureCurves.toResidual (D : LiteratureCurves) (w : Weil) : ResidualTwistedMoments := by
  constructor
  · intro p hp hp2 S T A _ _ hs ht ha _ _
    obtain ⟨C⟩ := D p hp2
    exact (C.second hp2 hs (hs.trans ht) ha).complete w hp2 hs (hs.trans ht) ha
  · intro p hp hp2 S A _ _ hs ha _ _ _
    obtain ⟨C⟩ := D p hp2
    exact (C.first hp2 hs (card_pos.mp (by omega))).complete w hp2 hs

/-- Both complete physical character-sum estimates at all odd primes, from
the same external curve inputs, including the untwisted diagonal case. -/
theorem LiteratureCurves.weil_and_movingRoot (D : LiteratureCurves) : Weil ∧ MovingRoot := by
  let w := D.toNormalizedWeil.toOddDegreeWeil.toWeil
  exact ⟨w,(D.toResidual w).toNormalized.toTwistedMoments.toMovingRoot w⟩

end Sarkozy.Target.MovingTrace
