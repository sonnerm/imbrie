import imbrie.QAEncoderFlat

/-! # The information discarded by packing is unique

Two labellings of the same physical expression can disagree only at
the principal labels. Any two quiet siblings are therefore identical.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat
variable {L : ℕ}

/-- A common structural description of two labelled expressions. -/
inductive Same (cut : QPBXM.Note L → Bool) : QPBXTC.CLEx L → QPBXTC.CLEx L → Prop
  | blank {e : QPBXTC.CEx L} (h : ∀ pl : QPBXTC.PlanC L, pl.cut = cut → QPBXTC.labelingsC pl e = [.opq e]) : Same cut (.opq e) (.opq e)
  | unary {k : QPBXT.UKind L} {z z' : Config L} {a b : QPBXTC.CLEx L} (hk : Plain k)
      (hd : ∀ d, k = .note d → cut d = false) (hz : (z,z') ∈ QPBXT.pairs ∅) (h : Same cut a b) :
      Same cut (.un k ∅ z z' a) (.un k ∅ z z' b)
  | word {c z₀ z₀' a b} {m : ℕ} {z z' : Fin m → Config L} {as bs : Fin m → QPBXTC.CLEx L}
      (hz : (z₀,z₀') ∈ QPBXT.pairs ∅) (hs : ∀ i : Fin m, (z i,z' i) ∈ QPBXT.pairs ∅)
      (h : Same cut a b) (hh : ∀ i, Same cut (as i) (bs i)) :
      Same cut (.word c ∅ z₀ z₀' a m (fun _ => ∅) z z' as)
        (.word c ∅ z₀ z₀' b m (fun _ => ∅) z z' bs)
  | shell {σ : QPBXT.SInfo L} {c κ z₀ z₀' w₀ w₀' a b} {m : ℕ} {nums : Fin m → QPBXTC.NumD L}
      {z z' : Fin m → Config L} {as bs : Fin m → QPBXTC.CLEx L}
      (hz : (z₀,z₀') ∈ QPBXT.pairs σ.S) (hw : (w₀,w₀') ∈ QPBXT.pairs σ.S)
      (hs : ∀ i : Fin m, (z i,z' i) ∈ QPBXT.pairs ∅) (h : Same cut a b) (hh : ∀ i, Same cut (as i) (bs i)) :
      Same cut (.shell σ c κ σ.S z₀ z₀' a m nums (fun _ => ∅) z z' as)
        (.shell σ c κ σ.S w₀ w₀' b m nums (fun _ => ∅) z z' bs)

private theorem pair {w w' : Config L × Config L} (h : w ∈ QPBXT.pairs ∅) (h' : w' ∈ QPBXT.pairs ∅) : w = w' := by
  have he (z z' : Config L) (hz : z ∈ QPBXW.labs ∅) (hz' : z' ∈ QPBXW.labs ∅) : z = z' :=
    funext fun x => ((mem_filter.mp hz).2 x (notMem_empty x)).trans
      ((mem_filter.mp hz').2 x (notMem_empty x)).symm
  obtain ⟨h₁,h₂⟩ := QPBXTCFiber.mem_pairs_labs h
  obtain ⟨h₃,h₄⟩ := QPBXTCFiber.mem_pairs_labs h'
  exact Prod.ext (he _ _ h₁ h₃) (he _ _ h₂ h₄)

private theorem equal_kids {m : ℕ} {z z' w w' : Fin m → Config L}
    (hz : ∀ i, (z i,z' i) ∈ QPBXT.pairs ∅) (hw : ∀ i, (w i,w' i) ∈ QPBXT.pairs ∅) :
    w = z ∧ w' = z' :=
  ⟨funext fun i => congrArg Prod.fst (pair (hw i) (hz i)),
    funext fun i => congrArg Prod.snd (pair (hw i) (hz i))⟩

theorem same (cut : QPBXM.Note L → Bool) : ∀ (e : QPBXTC.CEx L) (a b : QPBXTC.CLEx L),
    a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e → b ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e →
    Thread.Slots a → Thread.Slots b → Same cut a b := by
  intro e
  induction e with
  | tex _ | leaf _ _ | res _ _ _ =>
    intro a b ha hb _ _
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    exact .blank (fun _ _ => rfl)
  | pinch e ih | offd e ih | conj _ e ih =>
    intro a b ha hb hs ht
    obtain ⟨u,hu,a,ha',rfl⟩ := QPBXLabInj.mem_unItems ha
    obtain ⟨v,hv,b,hb',rfl⟩ := QPBXLabInj.mem_unItems hb
    obtain rfl := pair hu hv
    exact .unary trivial (fun _ h => by cases h) hu (ih a b ha' hb' hs.2 ht.2)
  | note d e ih =>
    intro a b ha hb hs ht
    rw [QPBXTC.labelingsC] at ha hb
    by_cases hd : cut d = true
    · simp only [QPBXTC.stdPlanC, hd, ↓reduceIte,List.mem_singleton] at ha hb
      subst_vars
      exact .blank (fun _ hc => by simp [QPBXTC.labelingsC,hc,hd])
    simp only [QPBXTC.stdPlanC,hd] at ha hb
    obtain ⟨u,hu,a,ha',rfl⟩ := QPBXLabInj.mem_unItems ha
    obtain ⟨v,hv,b,hb',rfl⟩ := QPBXLabInj.mem_unItems hb
    obtain rfl := pair hu hv
    exact .unary trivial (fun _ h => by cases h; exact Bool.eq_false_iff.mpr hd) hu
      (ih a b ha' hb' hs.2 ht.2)
  | word c e n es ih ihs =>
    intro a b ha hb hs ht
    obtain ⟨u,a,z,z',as,hu,ha',hz,hks,rfl⟩ := QPBXLabInj.mem_labelingsC_word ha
    obtain ⟨v,b,w,w',bs,hv,hb',hw,hkt,rfl⟩ := QPBXLabInj.mem_labelingsC_word hb
    have hs₀ := hs.1
    have hs₁ (i : Fin n) : (QPBXTC.stdPlanC cut).kidSites (.word c e n es) (i.val+1) = ∅ := (hs.2.2 i).1
    rw [hs₀] at hu hv ⊢
    simp only [hs₁] at hz hw ⊢
    obtain rfl := pair hu hv
    obtain ⟨rfl,rfl⟩ := equal_kids hz hw
    exact .word hu hz (ih a b ha' hb' hs.2.1 ht.2.1)
      (fun i => ihs i (as i) (bs i) (hks i) (hkt i) (hs.2.2 i).2.2 (ht.2.2 i).2.2)
  | shell σ c κ e n nums es ih ihs =>
    intro a b ha hb hs ht
    obtain ⟨u,a,z,z',as,hu,ha',hz,hks,rfl⟩ := QPBXLabInj.mem_labelingsC_shell ha
    obtain ⟨v,b,w,w',bs,hv,hb',hw,hkt,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hb
    obtain ⟨rfl,rfl⟩ := equal_kids hz hw
    exact .shell hu hv hz (ih a b ha' hb' hs.2.1 ht.2.1)
      (fun i => ihs i (as i) (bs i) (hks i) (hkt i) (hs.2.2 i).2.2 (ht.2.2 i).2.2)

end QAEncoder.Flat
