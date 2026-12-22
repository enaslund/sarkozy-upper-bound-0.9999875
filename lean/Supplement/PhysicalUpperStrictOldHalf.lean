module

public import Supplement.PhysicalUpperStrictCorrectedForms

/-! The old all-distinct eighteen-label law on the same chart as the SS repair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Labellings
open Sarkozy.TailCorr Sarkozy.Peyre

abbrev Full (F : Type) := LayerVertex ↪ F
def slot (j : Fin 2) : Position ↪ LayerVertex where
  toFun v := (v.1,v.2,j)
  inj' _ _ h := congrArg (fun v : LayerVertex => (v.1,v.2.1)) h

def readFull {F : Type} (j : Fin 2) (x : Full F) : Half F := (slot j).trans x

def fullEquiv {p : ℕ} [Fact p.Prime] : Full (ZMod p) ≃ ↥(injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))) where
  toFun x := ⟨x,(mem_inj_noEdge _ (fieldGraph_EE_noEdge _) x).2 x.injective⟩
  invFun y := ⟨y.val,(mem_inj_noEdge _ (fieldGraph_EE_noEdge _) y.val).1 y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_projection {A B F : Type} [Fintype A] [Fintype B] [Fintype F] [DecidableEq F]
    [Nonempty (A ↪ F)] [Nonempty (B ↪ F)] (e : A ↪ B) :
    (FiniteLaw.uniform (B ↪ F)).map (fun x => e.trans x) = FiniteLaw.uniform (A ↪ F) := by
  classical
  let ν := (FiniteLaw.uniform (B ↪ F)).map (fun x => e.trans x)
  have same (a b : A ↪ F) : ν.weight a=ν.weight b := by
    obtain ⟨σ,hσ⟩ := BlockAdapter.exists_perm_comp_eq a.injective b.injective
    let T := Equiv.embeddingCongr (Equiv.refl B) σ
    have h (x : B ↪ F) : e.trans (T x)=b ↔ e.trans x=a := by
      constructor
      · intro he
        ext i
        exact σ.injective ((congrArg (fun f : A ↪ F => f i) he).trans (congrFun hσ i).symm)
      · rintro rfl
        ext i; exact congrFun hσ i
    change (∑ x : B ↪ F,if e.trans x=a then (Fintype.card (B ↪ F):ℝ)⁻¹ else 0) = _
    change _ = ∑ x : B ↪ F,if e.trans x=b then (Fintype.card (B ↪ F):ℝ)⁻¹ else 0
    rw [←T.sum_comp (fun x => if e.trans x=b then (Fintype.card (B ↪ F):ℝ)⁻¹ else 0)]
    simp only [h]
  apply PartVLaws.law_ext
  intro a
  have total := ν.total
  simp only [←same a,sum_const,card_univ,nsmul_eq_mul] at total
  change ν.weight a=_
  change _=(Fintype.card (A ↪ F):ℝ)⁻¹
  rw [←one_div,eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),mul_comm]
  exact total

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))] [Nonempty (Full (ZMod p))]

theorem old_chart_marginal (k : Fin 2) (f : Half (ZMod p) → ℝ) :
    (FiniteLaw.uniform (Full (ZMod p))).expect (fun x => f (readFull k x)) =
      (FiniteLaw.uniform (Half (ZMod p))).expect f := by
  rw [←uniform_projection (F:=ZMod p) (slot k),FiniteLaw.expect_map]
  rfl

omit [Nonempty (Half (ZMod p))] in
theorem actual_old (hn : (injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).Nonempty)
    (f : (LayerVertex → ZMod p) → ℝ) :
    (graphLaw (fieldGraph .E .E (Fin 2)) hn).expect f =
      (FiniteLaw.uniform (Full (ZMod p))).expect (fun x => f x) := by
  rw [SpecData.graphLaw_expect',FiniteLaw.expect_uniform,←Finset.sum_attach]
  change (∑ x : ↥(injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))), f x.val) / _ = _
  rw [←fullEquiv.sum_comp (fun x => f x.val)]
  congr 2
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr fullEquiv.symm)

noncomputable def oldForm (f g : Half (ZMod p) → ℝ) : ℝ :=
  (FiniteLaw.uniform (Full (ZMod p))).expect (fun x => f (readFull 0 x)*g (readFull 1 x))

private noncomputable def extension (f : Half (ZMod p) → ℝ) (z : Position → ZMod p) : ℝ := by
  classical exact if h : Function.Injective z then f ⟨z,h⟩ else 0

omit [Fact p.Prime] [Nonempty (Half (ZMod p))] [Nonempty (Full (ZMod p))] in
private theorem extension_read (f : Half (ZMod p) → ℝ) (x : Full (ZMod p)) (k : Fin 2) :
    extension f (fun v => x (v.1,v.2,k))=f (readFull k x) := by
  classical exact dite_eq_left (readFull k x).injective

/-- Both the old and repaired centered estimates now use exactly the same
uniform norm on injective nine-label halves. -/
theorem old_bound (hp : 90≤p) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    |oldForm f g| ≤ (81/((p:ℝ)-89))*nrm (FiniteLaw.uniform _) f*nrm (FiniteLaw.uniform _) g := by
  have hn : (injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).Nonempty :=
    (fullEquiv (Classical.choice (inferInstance : Nonempty (Full (ZMod p))))).property |> fun h => ⟨_,h⟩
  have hc := corrLe_of_maxCorr_le (old_paper_price p hp hn) (extension f) (extension g)
  simp only [actual_old hn,extension_read,old_chart_marginal,hf,hg,true_implies] at hc
  change |oldForm f g| ≤ _ at hc
  apply hc.trans_eq
  unfold nrm ip
  have sqr (u : Half (ZMod p) → ℝ) (k : Fin 2) : (FiniteLaw.uniform (Full (ZMod p))).expect
      (fun x => u (readFull k x)^2)=(FiniteLaw.uniform _).expect (fun x => u x*u x) := by
    simpa only [pow_two] using old_chart_marginal k (fun x => u x*u x)
  rw [sqr,sqr]

omit [Nonempty (Half (ZMod p))] in
theorem old_symm (f g : Half (ZMod p) → ℝ) : oldForm f g=oldForm g f := by
  let e := Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.swap (0:Fin 2) 1))
  let T := Equiv.embeddingCongr e (Equiv.refl (ZMod p))
  have h₀ (x : Full (ZMod p)) : readFull 0 (T x)=readFull 1 x := by ext i; rfl
  have h₁ (x : Full (ZMod p)) : readFull 1 (T x)=readFull 0 x := by ext i; rfl
  unfold oldForm
  rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform,←T.sum_comp (fun x => f (readFull 0 x)*g (readFull 1 x))]
  simp only [h₀,h₁]
  congr 1
  exact sum_congr rfl fun x _ => mul_comm _ _

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
