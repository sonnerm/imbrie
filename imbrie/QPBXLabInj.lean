import imbrie.QPBXLabInjLab
import imbrie.QPBXLabAsm
import imbrie.QPRun
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm

/-! # QPBXLabInj · CODE-INJ-O: the labelings of the root are distinct and the two-pass code is injective

Nodup half: `labelingsC pl e` is duplicate free (`nodup_labelingsC`), by induction on `e`.
Injectivity half: pass 1 of the two-pass flow is injective on the labelings of one monomial
(`QPBXLabInjDec`: slot, spine and word decoders; `QPBXLabInjLab`: induction on the monomial), and
pass 1 is recovered from the code `pass1 ++ revL pass2` since both passes have the same length
(`flO_len`). Final theorem: `codeInjO`, for every rule family and every `Y`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx

namespace QPBXLabInj

variable {L : ℕ}

/-! ## 1. Nodup -/

theorem nodup_flatMap' {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ f x → z ∈ f y → x = y) : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hne
  show List.Disjoint (f x) (f y)
  rw [List.disjoint_left]
  intro z hzx hzy
  exact hne (hd x hx y hy z hzx hzy)

theorem nodup_choices {α : Type} : ∀ (m : ℕ) (ls : Fin m → List α), (∀ k, (ls k).Nodup) →
    (QPBXW.choices m ls).Nodup
  | 0, ls, _ => by simp [QPBXW.choices]
  | m + 1, ls, h => by
      simp only [QPBXW.choices]
      refine nodup_flatMap' _ _ (h 0) ?_ ?_
      · intro a _
        exact (nodup_choices m _ (fun k => h k.succ)).map (Fin.cons_right_injective (α := fun _ => α) a)
      · intro a _ a' _ z hz hz'
        simp only [List.mem_map] at hz hz'
        obtain ⟨f, _, rfl⟩ := hz
        obtain ⟨f', _, hf'⟩ := hz'
        have := congrFun hf' 0
        simpa using this.symm

theorem nodup_pairs (S : Finset (Fin L)) : (pairs S).Nodup := Finset.nodup_toList _

theorem nodup_slot {β : Type} (S : Finset (Fin L)) (l : List β) (hl : l.Nodup) {δ : Type}
    (g : Config L × Config L → β → δ)
    (hg : ∀ w w' b b', g w b = g w' b' → w = w' ∧ b = b') :
    ((pairs S).flatMap fun w => l.map (g w)).Nodup := by
  refine nodup_flatMap' _ _ (nodup_pairs S) ?_ ?_
  · intro w _
    refine hl.map_on ?_
    intro b _ b' _ h
    exact (hg w w b b' h).2
  · intro w _ w' _ z hz hz'
    simp only [List.mem_map] at hz hz'
    obtain ⟨b, _, rfl⟩ := hz
    obtain ⟨b', _, h⟩ := hz'
    exact (hg w' w b' b h).1.symm

theorem nodup_slotChoices {m : ℕ} (sites : Fin m → Finset (Fin L)) (ls : Fin m → List (CLEx L))
    (h : ∀ k, (ls k).Nodup) :
    (QPBXW.choices m fun k => (pairs (sites k)).flatMap fun w => (ls k).map fun a =>
      ((sites k, w), a)).Nodup := by
  refine nodup_choices m _ fun k => ?_
  refine nodup_slot _ _ (h k) (fun w a => ((sites k, w), a)) ?_
  intro w w' b b' hh
  simp only [Prod.mk.injEq] at hh
  exact ⟨hh.1.2, hh.2⟩

theorem slotF_inj {m : ℕ} {f f' : Fin m → (Finset (Fin L) × Config L × Config L) × CLEx L}
    (h1 : (fun k => (f k).1.1) = fun k => (f' k).1.1)
    (h2 : (fun k => (f k).1.2.1) = fun k => (f' k).1.2.1)
    (h3 : (fun k => (f k).1.2.2) = fun k => (f' k).1.2.2)
    (h4 : (fun k => (f k).2) = fun k => (f' k).2) : f = f' := by
  funext k
  exact Prod.ext (Prod.ext (congrFun h1 k) (Prod.ext (congrFun h2 k) (congrFun h3 k))) (congrFun h4 k)

theorem nodup_labelingsC (pl : PlanC L) : ∀ e : CEx L, (labelingsC pl e).Nodup
  | .tex e => by simp [labelingsC]
  | .leaf k X => by simp [labelingsC]
  | .res lg e n sh D => by simp [labelingsC]
  | .pinch e => by
      simp only [labelingsC]
      exact nodup_slot _ _ (nodup_labelingsC pl e) (fun w a => CLEx.un .pinch _ w.1 w.2 a)
        (fun w w' b b' h => by
          simp only [CLEx.un.injEq, true_and] at h
          exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩)
  | .offd e => by
      simp only [labelingsC]
      exact nodup_slot _ _ (nodup_labelingsC pl e) (fun w a => CLEx.un .offd _ w.1 w.2 a)
        (fun w w' b b' h => by
          simp only [CLEx.un.injEq, true_and] at h
          exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩)
  | .conj T e => by
      simp only [labelingsC]
      exact nodup_slot _ _ (nodup_labelingsC pl e) (fun w a => CLEx.un (.conj T) _ w.1 w.2 a)
        (fun w w' b b' h => by
          simp only [CLEx.un.injEq, true_and] at h
          exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · simp
      · exact nodup_slot _ _ (nodup_labelingsC pl e) (fun w a => CLEx.un (.note m) _ w.1 w.2 a)
          (fun w w' b b' h => by
            simp only [CLEx.un.injEq, true_and] at h
            exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩)
  | .word c s m sh => by
      simp only [labelingsC]
      refine nodup_flatMap' _ _ (nodup_pairs _) ?_ ?_
      · intro w0 _
        refine nodup_flatMap' _ _ (nodup_labelingsC pl s) ?_ ?_
        · intro a0 _
          refine (nodup_slotChoices _ _ (fun k => nodup_labelingsC pl (sh k))).map_on ?_
          intro f _ f' _ h
          simp only [CLEx.word.injEq, heq_eq_eq, true_and] at h
          obtain ⟨h1, h2, h3, h4⟩ := h
          exact slotF_inj h1 h2 h3 h4
        · intro a0 _ a0' _ z hz hz'
          simp only [List.mem_map] at hz hz'
          obtain ⟨f, _, rfl⟩ := hz
          obtain ⟨f', _, h⟩ := hz'
          simp only [CLEx.word.injEq, heq_eq_eq, true_and] at h
          exact h.1.symm
      · intro w0 _ w0' _ z hz hz'
        simp only [List.mem_flatMap, List.mem_map] at hz hz'
        obtain ⟨a0, _, f, _, rfl⟩ := hz
        obtain ⟨a0', _, f', _, h⟩ := hz'
        simp only [CLEx.word.injEq, heq_eq_eq, true_and] at h
        exact Prod.ext h.1.symm h.2.1.symm
  | .shell σ c κ0 p n nums cs => by
      simp only [labelingsC]
      refine nodup_flatMap' _ _ (nodup_pairs _) ?_ ?_
      · intro w0 _
        refine nodup_flatMap' _ _ (nodup_labelingsC pl p) ?_ ?_
        · intro a0 _
          refine (nodup_slotChoices _ _ (fun k => nodup_labelingsC pl (cs k))).map_on ?_
          intro f _ f' _ h
          simp only [CLEx.shell.injEq, heq_eq_eq, true_and] at h
          obtain ⟨h1, h2, h3, h4⟩ := h
          exact slotF_inj h1 h2 h3 h4
        · intro a0 _ a0' _ z hz hz'
          simp only [List.mem_map] at hz hz'
          obtain ⟨f, _, rfl⟩ := hz
          obtain ⟨f', _, h⟩ := hz'
          simp only [CLEx.shell.injEq, heq_eq_eq, true_and] at h
          exact h.1.symm
      · intro w0 _ w0' _ z hz hz'
        simp only [List.mem_flatMap, List.mem_map] at hz hz'
        obtain ⟨a0, _, f, _, rfl⟩ := hz
        obtain ⟨a0', _, f', _, h⟩ := hz'
        simp only [CLEx.shell.injEq, heq_eq_eq, true_and] at h
        exact Prod.ext h.1.symm h.2.1.symm

/-! ## 2. The code is injective -/

theorem length_revL : ∀ fs : List Flow, (QPBXLab.revL fs).length = fs.length
  | [] => rfl
  | f :: fs => by
      rw [QPBXLab.revL, List.length_append, length_revL fs]
      simp

/-- **CODE-INJ-O.** At a capped shell the labelings of the root are pairwise distinct and the
two-pass code is injective on them (every rule family, every `Y`). -/
theorem codeInjO {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) : QPBXLab.CodeInjOStmt Y := by
  intro L ω j i t _
  refine ⟨nodup_labelingsC _ _, ?_⟩
  intro τ hτ τ' hτ' h
  have hτ1 : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ
  have hτ1' : τ' ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ'
  have h1 := congrArg Term.flow h
  simp only [QPBXLab.toLExpO, QPBXLab.toTermO] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  set plusAt := plusRun F γ ω L
  set val := QPT2RL.actRow F γ L ω
  set q := CD.lo (key F γ ω L j i) + 1
  set keep : SInfo L → KRow → Bool := fun σ _ => Y.keep L ω j i t τ σ
  set keep' : SInfo L → KRow → Bool := fun σ _ => Y.keep L ω j i t τ' σ
  have hl := congrArg List.length h2
  simp only [List.length_append, length_revL] at hl
  have l1 := flO_len plusAt val keep (toL τ) q (fun _ => false)
  have l2 := flO_len plusAt val keep' (toL τ') q (fun _ => false)
  have hP : (QPBXLab.flO plusAt val keep (toL τ) q fun _ => false).1.length =
      (QPBXLab.flO plusAt val keep' (toL τ') q fun _ => false).1.length := by omega
  obtain ⟨hP1, -⟩ := List.append_inj h2 hP
  exact flO_inj_labelings plusAt val keep keep' _ _ τ hτ1 τ' hτ1' q (fun _ => false) hP1

end QPBXLabInj
