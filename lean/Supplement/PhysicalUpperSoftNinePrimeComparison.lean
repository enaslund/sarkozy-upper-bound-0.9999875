module

public import Supplement.PhysicalUpperSoftNineScaledForms
public import Supplement.PhysicalUpperSoftNineCoupling

/-! Published symmetric and skew prices for the corrected physical prime
coupling. The bound holds for arbitrary functions of the original full halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem prime_comparison (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed)
    (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) (physicalFixSize hp w hn hn₂ φ)) (f g : HalfSpace p k → ℝ) :
    let m := oldMarginal hn₂
    let Δ := fun u v => form P.pair u v-form (originalPair hn₂) u v
    |(Δ f g+Δ g f)/2|  ≤  (perSym k.castSucc:ℝ)*rp p*nrm m f*nrm m g ∧
    |(Δ f g-Δ g f)/2|  ≤  (perSkew k.castSucc:ℝ)*rp p*nrm m f*nrm m g := by
  intro m Δ
  let μ := halfLaw hn
  let F := center μ (pull f)
  let G := center μ (pull g)
  let N := nrm μ F*nrm μ G
  have N0 : 0 ≤ N := mul_nonneg (nrm_nonneg ..) (nrm_nonneg ..)
  have tr : oldFloor p k*N ≤ nrm m f*nrm m g := physical_norm_product hp h3 w h4 hn hn₂ φ hc f g
  have lift {x c t : ℝ} (t0 : 0 ≤ t) (h : |x| ≤ c*nrm μ F*nrm μ G) (price : c ≤ t*rp p*oldFloor p k) :
      |x| ≤ t*rp p*nrm m f*nrm m g := by
    have a := mul_le_mul_of_nonneg_right price N0
    have b := mul_le_mul_of_nonneg_left tr (mul_nonneg t0 (Frame.radius hp).1)
    rw [mul_assoc c] at h
    change |x| ≤ c*N at h
    nlinarith only [h,a,b]
  have dfg : chartForm P.pair F G-kernelForm μ μ (rawNorm hn (old k)) F G=Δ f g :=
    (congrArg (chartForm P.pair F G-·) (original_chart hn hn₂ h3 F G)).symm.trans (chart_center_change hp w hn hn₂ φ P f g)
  have dgf : chartForm P.pair G F-kernelForm μ μ (rawNorm hn (old k)) G F=Δ g f :=
    (congrArg (chartForm P.pair G F-·) (original_chart hn hn₂ h3 G F)).symm.trans (chart_center_change hp w hn hn₂ φ P g f)
  have h := physical_signed_repair hp h3 w h4 hn hn₂ φ hc P F G (expect_center ..) (expect_center ..)
  dsimp only at h
  rw [dfg,dgf] at h
  have s := physical_operator_price hp h3 w h4 hn hn₂ φ hc false
  have a := physical_operator_price hp h3 w h4 hn hn₂ φ hc true
  simp only [Bool.false_eq_true,ite_false,printedPrice] at s
  simp only [ite_true,add_zero,printedPrice] at a
  exact ⟨lift (by exact_mod_cast (show 0 ≤ perSym k.castSucc by fin_cases k <;> decide +kernel)) h.1 s,
    lift (by exact_mod_cast (show 0 ≤ perSkew k.castSucc by fin_cases k <;> decide +kernel)) h.2 a⟩

noncomputable def chosen (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed) :
    CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) (physicalFixSize hp w hn hn₂ φ) :=
  (physical_corrected_exists hp h3 w h4 hn hn₂ φ hc).choose

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
