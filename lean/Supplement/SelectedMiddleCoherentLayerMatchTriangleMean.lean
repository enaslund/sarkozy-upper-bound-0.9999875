module

public import Supplement.SelectedMiddleCoherentLayerMatchCoordinates
public import Supplement.SelectedMiddleRootTiltTriangles
public import Sarkozy.PartV.BlockLaw

/-! The raw character on one or two labels of a cyclic triangle has invariant
mean 0 or -1/p. The two triangle laws are independent before the six-label
distinctness conditioning. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.L20Cap
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles (triangle charts softLaw triangle_nonempty soft_expect)

variable {p : ℕ} [Fact p.Prime]

def sliceIndices (side part : Bool) (S : Support) := univ.filter fun i : Fin 3=>halfFeature side S (triBase part i)=true

theorem short_sizes : ∀ sc∈dictionary39,∀ b k : Bool,
    (sliceIndices b k sc.1).card=1 ∨ (sliceIndices b k sc.1).card=2 := by decide +kernel

private noncomputable def indicesTri : (Bool × Fin 3) ≃ Fin 6 :=
  Equiv.ofBijective (fun a=>triBase a.1 a.2) (by decide +kernel)

noncomputable def shortFeature (S : Finset (Fin 3)) (x : Fin 3→ZMod p) (t : ZMod p) := ∏ i∈S,chi (t-x i)

theorem split_feature (b : Bool) (S : Support) (x : L21.Half→ZMod p) (t : ZMod p) :
    rawFeature (halfFeature b S) (labels x) t =
      shortFeature (sliceIndices b false S) (charts x).1 t*shortFeature (sliceIndices b true S) (charts x).2 t := by
  have vertices : ∀ i : Fin 3,L21.v (triBase false i)=Tilt.Triangles.even i ∧ L21.v (triBase true i)=Tilt.Triangles.odd i := by decide +kernel
  rw [rawFeature,←indicesTri.prod_comp]
  change (∏ a : Bool × Fin 3,if halfFeature b S (triBase a.1 a.2) then chi (t-x (L21.v (triBase a.1 a.2))) else 1)=_
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,shortFeature,sliceIndices,prod_filter,
    fun i=>(vertices i).1,fun i=>(vertices i).2]
  rw [mul_comm]
  rfl

theorem triangle_mean (hp : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty) (S : Finset (Fin 3))
    (hs : S.card=1 ∨ S.card=2) (t : ZMod p) :
    |(graphLaw triangle hn).expect (fun x=>shortFeature S x t)| ≤ 1/(p:ℝ) := by
  let μ := graphLaw triangle hn
  let T := fun (a : ZMod p) (x : Fin 3→ZMod p)=>shortFeature S x a
  have inv (a : ZMod p) : μ.expect (T a)=μ.expect (T t) := by
    have tr := graphLaw_expect_affine triangle hn (α:=1) (by simp) (a-t) (T a)
    have eq (v : ZMod p) : a-(1*v+(a-t))=t-v := by rw [one_mul];abel
    simpa only [T,shortFeature,eq] using tr.symm
  have hF : ringChar (ZMod p)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have hsum : |μ.expect (fun x=>∑ a,T a x)|≤1 := by
    apply (μ.abs_expect_le _).trans
    rw [←μ.expect_const 1]
    apply Peyre.expect_mono_ae
    intro x hx
    have mem : x∈injLabellings (ZMod p) triangle := by by_contra h;exact hx (ite_eq_right h)
    have inj : Function.Injective x := fun i j e=>((mem_injLabellings_iff_feasible _ _).mp mem).1 i (mem_univ i) j (mem_univ j) e
    rcases hs with h|h
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp only [T,shortFeature,prod_singleton,sum_chi_shift hF,abs_zero,zero_le_one]
    · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h
      simp only [T,shortFeature,prod_insert (notMem_singleton.mpr ne),prod_singleton,
        sum_chi_mul_chi hF,inj.ne ne,ite_false]
      norm_num
  rw [L20Cap.expect_sum',sum_congr rfl (fun a _=>inv a),sum_const,card_univ,ZMod.card,nsmul_eq_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg p)] at hsum
  exact (le_div_iff₀ (show 0<(p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).mpr (by linarith only [hsum])

theorem soft_mean (hp : p≠2) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty)
    (b : Bool) (sc : Support × ℚ) (hs : sc∈dictionary39) (t : ZMod p) :
    |(softLaw hn).expect (fun x=>rawFeature (halfFeature b sc.1) (labels x) t)|≤ (1/(p:ℝ))^2 := by
  let U := fun x=>shortFeature (sliceIndices b false sc.1) x t
  let V := fun x=>shortFeature (sliceIndices b true sc.1) x t
  have e : (fun x=>rawFeature (halfFeature b sc.1) (labels x) t)=(fun xy=>U xy.1*V xy.2) ∘ charts := funext (fun x=>split_feature b _ x t)
  rw [e,soft_expect,FiniteLaw.expect_product]
  simp only [FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const,abs_mul]
  rw [pow_two]
  exact mul_le_mul (triangle_mean hp _ _ (short_sizes sc hs b false) t) (triangle_mean hp _ _ (short_sizes sc hs b true) t)
    (abs_nonneg _) (by positivity)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
