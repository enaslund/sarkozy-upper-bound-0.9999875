module

public import Supplement.MiddleRootPrimeInputs
public import Sarkozy.L20Cap.PrimeCapsPaper
public import Sarkozy.SpectralD.CxExpansion

/-! Identification of the physical two-layer chamber cut with the L20
rectangle chart in its actual coordinate order and normalization. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.Cuts Sarkozy.BlockAdapter Sarkozy.L20Cap
open Sarkozy.SpectralD Sarkozy.BlockInputs Sarkozy.Recentering

noncomputable abbrev cut := recordData (Fin 2)
abbrev Half := cut.cut.Half

def coord : Fin 6 → Fin 3×Fin 2 := ![(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)]
noncomputable def slot : Fin 6 ≃ Half :=
  (Equiv.ofBijective coord (by decide +kernel)).trans (recordHalfEquiv (Fin 2)).symm

theorem incidence (i j : Fin 6) : (i,j)∈G6.E ↔ (slot i,slot j)∈cut.halfGraph.E := by
  rw [recordHalfEquiv_edges]
  change _ ↔ ((recordHalfEquiv (Fin 2)) ((recordHalfEquiv (Fin 2)).symm (coord i)),
    (recordHalfEquiv (Fin 2)) ((recordHalfEquiv (Fin 2)).symm (coord j))) ∈ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact (by decide +kernel : ∀ i j : Fin 6, (i,j)∈G6.E ↔ (coord i,coord j)∈(foldGraph (Fin 2)).E) i j

theorem signs : ∀ i j : Fin 6, cut.sgn (slot i) (slot j)=D20Z i j := by decide +kernel
theorem cross_size : cut.crossPairs.card=16 := by decide +kernel

noncomputable def carry {F : Type*} (x : Fin 6 → F) (v : Half) := x (slot.symm v)

variable {p : ℕ} [Fact p.Prime]

private theorem cell (h3 : p%4=3) (i j : Fin 6) (v : ZMod p) :
    (if (slot i,slot j)∈cut.crossPairs then
      1+(quadraticChar (ZMod p) (Spectral.sgnF cut (slot i) (slot j)*v):ℝ) else 1) =
      1+crossD i j*chi v := by
  have h : cut.sgn (slot i) (slot j)=D20Z i j := signs i j
  have hc : crossD i j=(D20Z i j:ℝ) := by rw [crossD_eq_D20]; rfl
  have he : D20Z i j= -1∨D20Z i j=0∨D20Z i j=1 :=
    (by decide +kernel : ∀ i j : Fin 6, D20Z i j= -1∨D20Z i j=0∨D20Z i j=1) i j
  rcases he with he|he|he <;> simp [SpecData.crossPairs,Spectral.sgnF,h,he,hc,chi]
  exact L20Cap.chi_neg (JointRows.PaleyGauss.chi_neg_one h3) v

theorem soft (h3 : p%4=3) (x y : Fin 6 → ZMod p) :
    Cx.prodKer cut (carry x) (carry y)=softKernel x y := by
  classical
  unfold Cx.prodKer softKernel
  rw [←prod_ite_mem_eq,←(slot.prodCongr slot).prod_comp,Fintype.prod_prod_type]
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j _
  simp only [Equiv.prodCongr_apply,Prod.map_apply,carry,Equiv.symm_apply_apply]
  exact cell h3 i j _

theorem disjoint_iff (x y : CoreT (ZMod p) × PairT (ZMod p)) :
    Disjoint (univ.image (carry (labels x))) (univ.image (carry (labels y))) ↔ L20Cap.Disj x y := by
  rw [disjoint_left]
  constructor
  · intro h i j he
    apply h (a:=labels x i) (mem_image.mpr ⟨slot i,mem_univ _,by simp [carry]⟩)
    exact mem_image.mpr ⟨slot j,mem_univ _,by simp [carry,he]⟩
  · intro h t ht ht'
    obtain ⟨i,_,hi⟩ := mem_image.mp ht
    obtain ⟨j,_,hj⟩ := mem_image.mp ht'
    exact h (slot.symm i) (slot.symm j) (hi.trans hj.symm)

theorem raw (h3 : p%4=3) (x y : CoreT (ZMod p) × PairT (ZMod p)) :
    (2:ℝ)^16*cut.cutK (carry (labels x)) (carry (labels y))=K0 x y := by
  rw [←cross_size,Cx.cutK_expansion cut (by omega), K0]
  unfold Cx.collKer
  by_cases hd : L20Cap.Disj x y
  · rw [ite_eq_left ((disjoint_iff x y).2 hd),ite_eq_left hd,sub_zero,soft h3,Ksoft_eq_softKernel (JointRows.PaleyGauss.chi_neg_one h3)]
  · rw [ite_eq_right (fun he => hd ((disjoint_iff x y).1 he)),ite_eq_right hd,sub_self]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def physical (x : CoreT (ZMod p) × PairT (ZMod p)) : Half→ZMod p := carry (labels x)

theorem expect (hn : (injLabellings (ZMod p) cut.G).Nonempty) (h6 : 6≤Fintype.card (ZMod p))
    (f : (Half→ZMod p) → ℝ) :
    (cut.halfLaw hn).expect f=(L20Cap.halfLaw h6).expect (f ∘ physical) := by
  obtain hne := injLabellings_G6_nonempty h6
  exact (graphLaw_iso G6 cut.halfGraph slot incidence hne (cut.half_nonempty hn) f).trans
    (graphLaw_eq_halfLaw h6 hne (fun x => f (carry x)))

theorem normalizer (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) : (2:ℝ)^16*cut.cutZ hn=L20Cap.Z0 h6 := by
  rw [SpecData.cutZ,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul,expect hn h6]
  unfold L20Cap.Z0
  rw [kernelForm_apply]
  apply FiniteLaw.expect_congr; intro x
  simp only [Function.comp_apply,one_mul,mul_one]
  rw [←FiniteLaw.expect_const_mul,expect hn h6]
  exact FiniteLaw.expect_congr _ (fun y => raw h3 x y)

theorem normalized (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (x y : CoreT (ZMod p)×PairT (ZMod p)) :
    cut.cutK (physical x) (physical y)/cut.cutZ hn=L20Cap.cutT h6 x y := by
  rw [cutT,←raw h3,←normalizer h3 hn h6]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ)^16≠0)).symm

/-- The exact physical weighted quadratic form on the uniform records. -/
theorem uniform_form (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (f g : (Half → ZMod p) → ℝ) :
    let μ := cut.halfLaw hn
    kernelForm μ μ (wKer cut hn (weight p .uniform)) f g =
      kernelForm (L20Cap.halfLaw h6) (L20Cap.halfLaw h6) (L20Cap.cutT h6) (f ∘ physical) (g ∘ physical) := by
  let μ := cut.halfLaw hn
  have hk (x y : Half → ZMod p) : wKer cut hn (weight p .uniform) x y=cut.cutK x y/cut.cutZ hn := by
    simp only [wKer,weight,one_mul]
    change _ / (cut.cutZ hn * (graphLaw cut.G hn).expect (fun _ => (1:ℝ))) = _
    rw [FiniteLaw.expect_const,mul_one]
  dsimp only
  rw [kernelForm_apply,kernelForm_apply,expect hn h6]
  apply FiniteLaw.expect_congr; intro x
  dsimp only [Function.comp_apply]
  rw [expect hn h6]
  congr 1
  apply FiniteLaw.expect_congr; intro y
  simp only [Function.comp_apply,hk,normalized h3 hn h6]

theorem norm (hn : (injLabellings (ZMod p) cut.G).Nonempty) (h6 : 6≤Fintype.card (ZMod p))
    (f : (Half → ZMod p) → ℝ) : nrm (cut.halfLaw hn) f=nrm (L20Cap.halfLaw h6) (f ∘ physical) := by
  unfold nrm ip
  rw [expect hn h6]; rfl

end Sarkozy.RecordInduction.MiddleRoot.L20
