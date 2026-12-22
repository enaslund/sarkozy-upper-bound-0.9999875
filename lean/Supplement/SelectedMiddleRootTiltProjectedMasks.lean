module

public import Supplement.SelectedMiddleRootTiltTriangleLeading
public import Supplement.SelectedCountingForm
public import Sarkozy.TraceMixing.Pair

/-! The fifteen nonstars using two coordinates of each triangle cost only
`d₂ q` each, by the exact arc marginal and the two matching transforms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Masks
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Mixing
open Sarkozy.Influence (OpBound chiR)
variable {p : ℕ} [Fact p.Prime]

def twoMasks := Layer.masks51.filter (fun M => Layer.outCoords M=2 ∧ Layer.inCoords M=2)

private theorem layouts : ∀ M∈twoMasks, ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
    (M={(a,c),(b,d)} ∨ M=insert (a,d) {(a,c),(b,d)}) := by decide +kernel

private theorem partition_size : twoMasks.card=15 ∧ (Layer.masks51\twoMasks).card=36 := by decide +kernel

def readPair {F : Type*} (a b : Fin 3) (x : Config F) : F×F := (x a,x b)

private theorem pair_joint (μ : FiniteLaw (Config (ZMod p))) (a b : Fin 3) (z : ZMod p×ZMod p) :
    srcWeight (TraceMixing.pairJoint μ a b) z = (μ.map (readPair a b)).weight z := by
  classical
  simp only [srcWeight,TraceMixing.pairJoint,FiniteLaw.map,readPair]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  by_cases he : (x a,x b)=z
  · simp [Prod.mk.injEq,he]
  · simp [Prod.mk.injEq,he]

private theorem pair_weight (hp2 : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (a b : Fin 3) (hab : a≠b) (z : ZMod p×ZMod p) :
    ((graphLaw triangle hn).map (readPair a b)).weight z ≤ 2/((p:ℝ)*(p-1)) := by
  let μ := graphLaw triangle hn
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have nn : 0≤2/((p:ℝ)*(p-1)) := by positivity
  have dir (a b : Fin 3) (he : (a,b)∈triangle.E) (z : ZMod p × ZMod p) :
      (μ.map (readPair a b)).weight z≤2/((p:ℝ)*(p-1)) := by
    rw [←pair_joint, TraceMixing.srcWeight_pairJoint triangle hn hp2 he z.1 z.2]
    split <;> first | rfl | exact nn
  rcases (by decide +kernel : ∀ a b : Fin 3,a≠b → (a,b)∈triangle.E∨(b,a)∈triangle.E) a b hab with h|h
  · exact dir a b h z
  · have ez : (μ.map (readPair a b)).weight z = (μ.map (readPair b a)).weight z.swap := by
      simp only [FiniteLaw.map,readPair,Prod.ext_iff]
      simp only [Prod.fst_swap,Prod.snd_swap,and_comm]
    exact ez.trans_le (dir b a h z.swap)

theorem two_form (hp2 : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    {M : Mask} (hM : M∈twoMasks) (f g : Config (ZMod p)→ℝ) :
    let μ := graphLaw triangle hn
    |kernelForm μ μ (monomial M) f g|≤Layer.d2 (1/(p:ℝ))*(1/(p:ℝ))*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  obtain ⟨a,b,c,d,hab,hcd,hM'⟩ := layouts _ hM
  let mid (x y : ZMod p) := cell M a d x y
  let K (x y : ZMod p×ZMod p) :=
    chiR (sign a c*(y.1-x.1))*chiR (sign b d*(y.2-x.2))*mid x.1 y.2
  have signs (i j : Fin 3) : sign (p:=p) i j=1∨sign (p:=p) i j= -1 := by unfold sign; split <;> simp
  have hop : OpBound univ univ K p := by
    have hm (x y : ZMod p) : |mid x y|≤1 := by
      unfold mid cell; split
      · exact Extraction.chiR_sign_mul_abs_le _ _
      · simp
    have h := Extraction.insertedMultipliers_opBound (cout:=1) (cin:=1) hp2 (signs a c) (signs b d)
      (fun _ _ => (1:ℝ)) mid (fun _ _ => (1:ℝ)) (fun _ _ => by norm_num) hm (fun _ _ => by norm_num)
    exact Extraction.OpBound.congr' h (fun _ _ => by simp [K]) (by simp [Real.sq_sqrt (Nat.cast_nonneg _)])
  have mk : monomial (p:=p) M = fun x y => K (readPair a b x) (readPair c d y) := by
    funext x y
    have ee : (a,c)≠(b,d) := fun e => hab (congrArg Prod.fst e)
    have ea : (a,d)≠(a,c) := fun e => hcd (congrArg Prod.snd e).symm
    have eb : (a,d)≠(b,d) := fun e => hab (congrArg Prod.fst e)
    have en : (a,d)∉({(a,c),(b,d)}:Mask) := by simp [ea,eb]
    rw [monomial_eq]
    rcases hM' with he|he <;> simp [he,K,readPair,mid,cell,term,en,ee]
    ring
  rw [mk]
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ha : 0≤2/((p:ℝ)*(p-1)) := by positivity
  have e : (p:ℝ)*(2/((p:ℝ)*(p-1)))=Layer.d2 (1/(p:ℝ))*(1/(p:ℝ)) := by
    unfold Layer.d2; field_simp
  exact (projection_norm_iff μ (readPair a b) (readPair c d) K _).1
    (fun f g => (kernelForm_of_counting_norm _ _ K ha (Nat.cast_nonneg _) (pair_weight hp2 hn _ _ hab)
      (pair_weight hp2 hn _ _ hcd) hop f g).trans_eq (by rw [e])) f g

theorem nonstar_projected (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (f g : Config (ZMod p)→ℝ) :
    let μ := graphLaw triangle hn
    let q := 1/(p:ℝ)
    |kernelForm μ μ nonstar f g| ≤ (15*Layer.d2 q+36*Layer.dMu q)*q*nrm μ f*nrm μ g := by
  let μ := graphLaw triangle hn
  let F (M : Mask) := kernelForm μ μ (monomial M) f g
  have sum_form (S : Finset Mask) : kernelForm μ μ (fun x y => ∑ M∈S,monomial M x y) f g=∑ M∈S,F M := by
    induction S using Finset.induction_on with
    | empty => simp [kernelForm,LinearMap.mk₂_apply]
    | @insert a S ha ih =>
      simp only [sum_insert ha]
      rw [←ih,Layer.kernelForm_add_kernel]
  have sub : twoMasks⊆Layer.masks51 := filter_subset _ _
  change |kernelForm μ μ (fun x y => ∑ M∈Layer.masks51,monomial M x y) f g|≤_
  rw [sum_form,←sum_sdiff sub]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun M hM =>
    mask_form h3 hn (mem_sdiff.mp hM).1 f g)) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun M hM =>
    two_form (by omega) hn hM f g))).trans_eq
  simp only [sum_const,partition_size.1,partition_size.2,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Masks
