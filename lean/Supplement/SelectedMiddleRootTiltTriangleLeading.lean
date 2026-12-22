module

public import Supplement.SelectedMiddleRootTiltNonstar

/-! The twelve leading monomials of the physical six-cycle component and
their row against the constant function on the oriented-triangle law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Masks
open Finset Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.Influence (chiR)

variable {p : ℕ} [Fact p.Prime]

private def edge (t : Fin 3 × Bool) : Fin 3 × Fin 3 := (if t.2 then t.1+2 else t.1+1,t.1)

private theorem edges : Function.Injective edge ∧ Layer.crossEdges=univ.image edge := by decide +kernel

private def shape (t : Fin 4 × Fin 3) : Mask :=
  (![{(t.2+2,t.2)},{(t.2+1,t.2)},{(t.2+2,t.2),(t.2+1,t.2)},
    {(t.2,t.2+1),(t.2,t.2+2)}] : Fin 4 → Mask) t.1

private theorem all_masks : Function.Injective shape ∧
    Layer.crossEdges.powerset=insert ∅ (univ.image shape∪Layer.masks51) ∧
    (∅ : Mask) ∉ univ.image shape ∪ Layer.masks51 ∧
    Disjoint (univ.image shape) Layer.masks51 := by decide +kernel

noncomputable def term (x y : Config (ZMod p)) (e : Fin 3 × Fin 3) :=
  chiR (sign e.1 e.2 * (y e.2-x e.1))

theorem monomial_eq (M : Mask) (x y : Config (ZMod p)) :
    monomial M x y=∏ e ∈ M,term x y e := by
  rw [←prod_ite_mem_eq, Fintype.prod_prod_type]
  rfl

private theorem plus_term (x y : Config (ZMod p)) (j : Fin 3) :
    term x y (j+2,j)=chi (y j-x (j+2)) := by simp [term,sign]; rfl

private theorem minus_term (h3 : p%4=3) (x y : Config (ZMod p)) (j : Fin 3) :
    term x y (j+1,j)= -chi (y j-x (j+1)) := by
  have hj := (by decide +kernel : ∀ j : Fin 3, j+1 ≠ j+2) j
  simp only [term,sign,hj,↓reduceIte]
  apply (congrArg chiR (neg_one_mul _)).trans
  exact chi_neg (JointRows.PaleyGauss.chi_neg_one h3) _

/-- The two single edges, the column star and the row star with index `j`. -/
noncomputable def leading (x y : Config (ZMod p)) : ℝ := ∑ j : Fin 3,
    (chi (y j-x (j+2))-chi (y j-x (j+1)) -
      chi (y j-x (j+2))*chi (y j-x (j+1)) -
      chi (y (j+1)-x j)*chi (y (j+2)-x j))

private theorem leading_eq (h3 : p%4=3) (x y : Config (ZMod p)) :
    ∑ t : Fin 4 × Fin 3, monomial (shape t) x y = leading x y := by
  have h (j : Fin 3) : j+2≠j+1 := (by decide +kernel : ∀ j : Fin 3, j+2≠j+1) j
  have hr (j : Fin 3) : term x y (j,j+1)=chi (y (j+1)-x j) ∧
      term x y (j,j+2)= -chi (y (j+2)-x j) := by
    have a := plus_term x y (j+1)
    have b := minus_term h3 x y (j+2)
    rw [show j+1+2=j from (by decide +kernel : ∀ j : Fin 3,j+1+2=j) j] at a
    rw [show j+2+1=j from (by decide +kernel : ∀ j : Fin 3,j+2+1=j) j] at b
    exact ⟨a,b⟩
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl; intro j _
  rw [Fin.sum_univ_four]
  change monomial {(j+2,j)} x y + monomial {(j+1,j)} x y +
    monomial {(j+2,j),(j+1,j)} x y + monomial {(j,j+1),(j,j+2)} x y = _
  simp only [monomial_eq,prod_singleton]
  have hc : (j+2,j)≠(j+1,j) := fun he => h j (congrArg Prod.fst he)
  have hs : (j,j+1)≠(j,j+2) := fun he => h j (congrArg Prod.snd he).symm
  simp only [prod_pair hc,prod_pair hs,plus_term,minus_term h3,(hr j).1,(hr j).2]; ring

/-- Powerset expansion of the actual six-cycle in its signed monomials. -/
theorem phi_expand (h3 : p%4=3) (x y : Config (ZMod p)) :
    phi x y=∑ M∈Layer.crossEdges.powerset,monomial M x y := by
  have ep : (∏ e ∈ Layer.crossEdges, (1+term x y e))=phi x y := by
    rw [edges.2,prod_image edges.1.injOn,Fintype.prod_prod_type]
    unfold phi
    apply prod_congr rfl; intro j _
    simp only [Fintype.prod_bool,edge,↓reduceIte,Bool.false_eq_true,plus_term,minus_term h3,column]
    ring
  rw [←ep,prod_one_add]; simp only [monomial_eq]

def nonemptyMasks := Layer.crossEdges.powerset.erase ∅

theorem mask_count : nonemptyMasks.card=63 := by decide +kernel

theorem nonempty_expand (h3 : p%4=3) (x y : Config (ZMod p)) :
    phi x y-1=∑ M∈nonemptyMasks,monomial M x y := by
  have h : (∅ : Mask)∈Layer.crossEdges.powerset := mem_powerset.mpr (empty_subset _)
  have e := sum_erase_add Layer.crossEdges.powerset (fun M=>monomial M x y) h
  rw [monomial_eq (∅ : Mask),prod_empty,←phi_expand h3] at e
  unfold nonemptyMasks;linarith only [e]

/-- The nonstar estimate applies exactly to the remainder after removing the
constant and the six single-edge and six two-edge-star terms from Φ. -/
theorem phi_decomposition (h3 : p%4=3) (x y : Config (ZMod p)) :
    phi x y=1+leading x y+nonstar x y := by
  rw [phi_expand h3,all_masks.2.1,sum_insert all_masks.2.2.1,sum_union all_masks.2.2.2,
    sum_image all_masks.1.injOn,monomial_eq (∅ : Mask),prod_empty,leading_eq h3,←add_assoc]
  rfl


private theorem injective_of_weight (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (x : Config (ZMod p)) (hw : (graphLaw triangle hn).weight x ≠ 0) : Function.Injective x := by
  have hx : x ∈ injLabellings (ZMod p) triangle := by
    by_contra hh; exact hw (ite_eq_right hh)
  exact fun i j he => ((mem_injLabellings_iff_feasible _ _).mp hx).1 i (mem_univ _) j (mem_univ _) he

/-- Invariance under all translations and the two-root character sum determine
the row of a star pointing away from its single fixed vertex. -/
private theorem star_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    {i j : Fin 3} (hij : i≠j) (a : ZMod p) :
    (graphLaw triangle hn).expect (fun y => chi (y i-a)*chi (y j-a))= -1/(p:ℝ) := by
  let μ := graphLaw triangle hn
  let T (b : ZMod p) (y : Config (ZMod p)) := chi (y i-b)*chi (y j-b)
  have inv (b : ZMod p) : μ.expect (T b)=μ.expect (T a) := by
    have tr := PartV.graphLaw_expect_affine triangle hn (α:=1) (by simp) (b-a) (T b)
    have eq (v : ZMod p) : 1*v+(b-a)-b=v-a := by ring
    simpa only [T,eq] using tr.symm
  have avg (y : Config (ZMod p)) (hw : μ.weight y ≠ 0) : ∑ b,T b y = -1 := by
    have hs b : T b y=chi (b-y i)*chi (b-y j) := by
      unfold T
      rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) (y i) b,
        chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) (y j) b,neg_mul_neg]
    simp only [hs, sum_chi_mul_chi (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega),
      (injective_of_weight hn y hw).ne hij,↓reduceIte]
  have tot := L20Cap.expect_sum' μ (fun b y => T b y)
  rw [sum_congr rfl (fun b _ => inv b),sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    Peyre.expect_congr_ae μ avg,FiniteLaw.expect_const] at tot
  change μ.expect (T a) = _
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).2
  linarith only [tot]

/-- Every nonzero triangle row sees exactly six constant contributions q from
the uncentered two-edge stars and zero from the six single edges. -/
theorem leading_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (x : Config (ZMod p)) (hx : Function.Injective x) :
    (graphLaw triangle hn).expect (leading x) = 6*(1/(p:ℝ)) := by
  let μ := graphLaw triangle hn
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hIdx (j : Fin 3) : j+2≠j+1 := (by decide +kernel : ∀ j : Fin 3,j+2≠j+1) j
  have single (j : Fin 3) (a : ZMod p) : μ.expect (fun y => chi (y j-a))=0 := by
    rw [PartV.graphLaw_vertex_uniform triangle hn j (fun z => chi (z-a)),FiniteLaw.expect_uniform,
      sum_chi_shift hF,zero_div]
  have col (j : Fin 3) : μ.expect (fun y => chi (y j-x (j+2))*chi (y j-x (j+1)))= -1/(p:ℝ) := by
    rw [PartV.graphLaw_vertex_uniform triangle hn j (fun z => chi (z-x (j+2))*chi (z-x (j+1))),
      FiniteLaw.expect_uniform,sum_chi_mul_chi hF,ite_eq_right (hx.ne (hIdx j)),ZMod.card]
  unfold leading
  rw [L20Cap.expect_sum']
  have hj (j : Fin 3) : μ.expect (fun y => chi (y j-x (j+2))-chi (y j-x (j+1))-
      chi (y j-x (j+2))*chi (y j-x (j+1))-chi (y (j+1)-x j)*chi (y (j+2)-x j))=2*(1/(p:ℝ)) := by
    have sr : μ.expect (fun y => chi (y (j+1)-x j)*chi (y (j+2)-x j))= -1/(p:ℝ) :=
      star_row h3 hn (hIdx j).symm (x j)
    simp only [FiniteLaw.expect_sub,single,col,sr]
    ring
  rw [sum_congr rfl (fun j _ => hj j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

/-- The row half of (L1), at the certificate's exact `6+51 dMu` budget, now
follows from the character identities and the verified 51 matching estimates. -/
theorem component_row (h3 : p%4=3) (hn : (injLabellings (ZMod p) triangle).Nonempty)
    (f : Config (ZMod p) → ℝ) :
    let μ := graphLaw triangle hn
    |kernelForm μ μ (fun x y => phi x y-1) f (fun _ => 1)| ≤
      (6+51*Layer.dMu (1/(p:ℝ)))*(1/(p:ℝ))*nrm μ f := by
  let μ := graphLaw triangle hn
  have decomp : kernelForm μ μ (fun x y => phi x y-1) f (fun _ => 1) =
      kernelForm μ μ leading f (fun _ => 1)+kernelForm μ μ nonstar f (fun _ => 1) := by
    simp only [phi_decomposition h3,show ∀ a b : ℝ, 1+a+b-1=a+b by intros;ring,
      kernelForm,LinearMap.mk₂_apply,mul_add,add_mul,sum_add_distrib]
  have lead : kernelForm μ μ leading f (fun _ => 1) = μ.expect f*(6*(1/(p:ℝ))) := by
    rw [kernelForm_apply,←FiniteLaw.expect_mul_const]
    simp only [mul_one]
    exact Peyre.expect_congr_ae μ fun x hx => congrArg (f x * ·) (leading_row h3 hn x (injective_of_weight hn x hx))
  have h := nonstar_form h3 hn f (fun _ => 1)
  dsimp only at h
  rw [nrm_one,mul_one] at h
  change |kernelForm μ μ _ f _| ≤ _
  rw [decomp]
  apply (abs_add_le _ _).trans
  rw [lead,abs_mul,abs_of_nonneg (show 0≤6*(1/(p:ℝ)) by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_right (abs_expect_le_nrm μ f) (by positivity)) h).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Masks
