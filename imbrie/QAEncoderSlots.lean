import imbrie.QPBXTCLinkRun
import imbrie.QPBXLabInjLab
import imbrie.QPT2Cover
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTermsC

/-! # Positions that carry slots and jumps on physical terms

Only shell principals carry labels. Ordinary colleagues are shells.
Connector roots are either opaque or notes, so their incoming jump never
shares a header with an exposed rotation. No restriction is placed on
rotations inside the history of a connector.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPT2Cover
open QPBXM QPBXTC QPBXTCLink

namespace QAEncoder.Thread
variable {L : ℕ}

def Connector : CLEx L → Prop
  | .opq _ | .un (.note _) .. => True
  | _ => False

def Colleague : CLEx L → Prop
  | .shell .. => True
  | _ => False

def Slots : CLEx L → Prop
  | .opq _ => True
  | .un _ S _ _ a => S = ∅ ∧ Slots a
  | .word _ S₀ _ _ a _ S _ _ as =>
    S₀ = ∅ ∧ Slots a ∧ ∀ i, S i = ∅ ∧ Colleague (as i) ∧ Slots (as i)
  | .shell σ _ _ S₀ _ _ a _ _ S _ _ as =>
    S₀ = σ.S ∧ Slots a ∧ ∀ i, S i = ∅ ∧ Connector (as i) ∧ Slots (as i)

private def Valid (e : CEx L) := ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e → Slots τ

private theorem hidden {e : CEx L}
    (h : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) : Valid e := by
  intro cut τ hτ
  rw [h, List.mem_singleton] at hτ
  subst τ
  trivial

private theorem note (d : Note L) {e : CEx L} (h : Valid e) : Valid (.note d e) := by
  intro cut τ hτ
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ; trivial
  · obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    exact ⟨rfl, h _ _ ha⟩

private theorem pinch {e : CEx L} (h : Valid e) : Valid (.pinch e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact ⟨rfl, h _ _ ha⟩

private theorem offd {e : CEx L} (h : Valid e) : Valid (.offd e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact ⟨rfl, h _ _ ha⟩

private theorem rotate (V : Op L) {e : CEx L} (h : Valid e) : Valid (.conj V e) := by
  intro cut τ hτ
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact ⟨rfl, h _ _ ha⟩

private def Item (e : CEx L) : Prop :=
  ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e → Connector τ ∧ Slots τ

private theorem item_note {e : CEx L} (ht : IsNote e) (h : Valid e) : Item e := by
  intro cut τ hτ
  refine ⟨?_, h _ _ hτ⟩
  cases e with
  | note =>
    rw [labelingsC] at hτ
    split at hτ
    · obtain rfl := List.mem_singleton.mp hτ; trivial
    · obtain ⟨_, _, _, _, rfl⟩ := QPBXLabInj.mem_unItems hτ; trivial
  | _ => cases ht

private def Shell (e : CEx L) : Prop :=
  ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e → Colleague τ ∧ Slots τ

private theorem shell {σ : QPBXT.SInfo L} {c κ} {e : CEx L} {m : ℕ} {nums : Fin m → NumD L}
    {cs : Fin m → CEx L} (h : Valid e) (hc : ∀ i, Item (cs i)) :
    Shell (.shell σ c κ e m nums cs) := by
  intro cut τ hτ
  obtain ⟨_, _, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  exact ⟨trivial, rfl, h _ _ ha, fun i => ⟨rfl, hc i _ _ (has i)⟩⟩

private def NoRef (e : CEx L) := ∀ V, e ≠ .leaf .ref V

private theorem no_ref {e : CEx L} (h : IsNote e) : NoRef e := by
  rintro _ rfl
  cases h

private theorem word {c : ℝ} {e : CEx L} {m : ℕ} {sh : Fin m → CEx L}
    (hn : NoRef e) (h : Valid e) (hs : ∀ i, Shell (sh i)) : Valid (.word c e m sh) := by
  intro cut τ hτ
  have hk (k : ℕ) : (stdPlanC cut).kidSites (.word c e m sh) k = ∅ := by
    cases e with
    | leaf l V => cases l <;> first | rfl | exact (hn _ rfl).elim
    | _ => rfl
  obtain ⟨_, _, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  exact ⟨hk _, h _ _ ha, fun i => ⟨hk _, hs i _ _ (has i)⟩⟩

private structure Ledger {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Valid (e.ord i)
  pend : ∀ q, Valid (e.pend q)
  atom : ∀ a, Valid (e.atom a)

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : CExP Y}
    (h : Ledger e) (hs : Stamped e) : Ledger (e.pass P k) := by
  have accepted (x : Weak.AccIx P Y.st) : Shell (cshellEx P k e x) :=
    shell (offd (h.ord _)) (fun _ => item_note (hs.atom _) (h.atom _))
  have seed (s : Weak.Seed P Y.st) : NoRef (cseedEx P k e s) ∧ Valid (cseedEx P k e s) := by
    obtain ⟨⟨i, κ⟩, _⟩ := s
    cases κ
    · exact ⟨no_ref (hs.ord _), h.ord _⟩
    · exact ⟨(by intro V hx; cases hx), pinch (h.ord _)⟩
    · exact ⟨(by intro V hx; cases hx), offd (h.ord _)⟩
    · exact ⟨(by intro V hx; cases hx), hidden (fun _ => rfl)⟩
    · exact ⟨no_ref (hs.ord _), h.ord _⟩
  have work (w : Weak.Word P Y.st) : Valid (cwordEx P k e w) :=
    word (seed _).1 (seed _).2 (fun _ => accepted _)
  constructor
  · rintro (i | w)
    · exact note _ (h.ord _)
    · exact note _ (work _)
  · rintro ((q | i | w | w) | z)
    · exact note _ (h.pend _)
    · exact note _ (hidden (fun _ => rfl))
    · exact note _ (work _)
    · exact note _ (word (no_ref (hs.pend _)) (h.pend _) (fun _ => accepted _))
    · exact note _ (word (by intro V h; cases h) (hidden (fun _ => rfl)) (fun _ => accepted _))
  · rintro (a | i)
    · exact note _ (h.atom _)
    · exact note _ (pinch (h.ord _))

private theorem carry {Z : GState L} {e : CExP Z} (g : GData Z)
    (h : Ledger e) : Ledger (e.step g) where
  ord := by
    rintro (i | q)
    · exact note _ (rotate _ (h.ord _))
    · exact note _ (rotate _ (h.pend _))
  pend _ := note _ (rotate _ (h.pend _))
  atom := by
    rintro (a | t)
    · exact note _ (h.atom _)
    · exact note _ (hidden (fun _ => rfl))

private theorem run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, Ledger (texCAt F γ ω L j)
  | 0 => by constructor <;> intro i <;> exact note _ (hidden (fun _ => rfl))
  | j+1 => carry _ (pass _ j (run F γ ω L j) (stamped_run _ _ _ _ _ _ j))

theorem physical_slots {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) : Slots τ := by
  have hs : Shell (texShellAtC F γ ω L j i t) := by
    refine shell (offd ((run F γ ω L j).ord _)) ?_
    intro k c a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨trivial, trivial⟩
  exact (hs _ _ hτ).2

end QAEncoder.Thread
