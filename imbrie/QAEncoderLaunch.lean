import imbrie.QPBXBitsGeo
import imbrie.QPBXEncG
import imbrie.QPBXLabInjLab
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncF

/-! # The first rotation of a tracked connector

A connector comes from promotion of an ordinary record. Its uncut
history consists of notes, a pinch, and more notes up to a rotation.
The only other possibility has no tracked sites. Thus each connector
with a nonempty jump has a rotation below it with exactly the same set
of tracked sites. This works for arbitrary cuts, even if the connector
has survived many steps since promotion.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW QPRun QPT2Cover
open QPBXM QPBXT QPBXTC QPBXEncF QPBXEncG

namespace QAEncoder.Launch
variable {L : ℕ}

def Begins (a : LEx L) : Prop :=
  usubF a ≠ ∅ → ∃ q T S z z' b, atP a q = some (.un (.conj T) S z z' b) ∧
    usubF (.un (.conj T) S z z' b) = usubF a

def Ready : CLEx L → Prop
  | .opq _ => True
  | .un _ _ _ _ a => Ready a
  | .word _ _ _ _ a _ _ _ _ as => Ready a ∧ ∀ i, Ready (as i)
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as =>
    Ready a ∧ ∀ i, Begins (as i).toL ∧ Ready (as i)

private def Shield (e : CEx L) := ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e → Ready τ
private def Record (e : CEx L) := ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e →
  Begins τ.toL ∧ Ready τ

private theorem closed {e : CEx L} (h : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) :
    Record e := by
  intro cut τ hτ
  obtain rfl := List.mem_singleton.mp ((h cut) ▸ hτ : τ ∈ [.opq e])
  exact ⟨fun hn => (hn rfl).elim, trivial⟩

private theorem Record.shield {e : CEx L} (h : Record e) : Shield e :=
  fun cut τ hτ => (h cut τ hτ).2

private theorem unary {a : CLEx L} (h : Begins a.toL) (k : UKind L) (z z' : Config L) :
    Begins (CLEx.un k ∅ z z' a).toL := by
  have he : usubF (CLEx.un k ∅ z z' a).toL = usubF a.toL := by
    rw [CLEx.toL, usubF, QPBXBitsGeo.img_empty, empty_union]
  intro hn
  obtain ⟨q,T,S,u,v,b,hq,hh⟩ := h (he ▸ hn)
  exact ⟨0::q,T,S,u,v,b, by rw [CLEx.toL,atP]; exact hq, hh.trans he.symm⟩

private theorem note {e : CEx L} (d : Note L) (h : Record e) : Record (.note d e) := by
  intro cut τ hτ
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ
    exact ⟨fun hn => (hn rfl).elim,trivial⟩
  · obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
    exact ⟨unary (h cut a ha).1 _ _ _, (h cut a ha).2⟩

private theorem pass_note {e : CEx L} (d : Note L) (h : Shield e) : Shield (.note d e) := by
  intro cut τ hτ
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ
    trivial
  · obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
    exact h cut a ha

private theorem pinch {e : CEx L} (h : Record e) : Record (.pinch e) := by
  intro cut τ hτ
  obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact ⟨unary (h cut a ha).1 _ _ _, (h cut a ha).2⟩

private theorem offd {e : CEx L} (h : Shield e) : Shield (.offd e) := by
  intro cut τ hτ
  obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact h cut a ha

private theorem rotate {e : CEx L} (T : Op L) (h : Shield e) : Record (.conj T e) := by
  intro cut τ hτ
  obtain ⟨_,_,a,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact ⟨fun _ => ⟨[],T,_,_,_,_,atP_nil _,rfl⟩, h cut a ha⟩

private theorem word {c s m sh} (h : Shield (L := L) s) (hs : ∀ i, Shield (sh i)) :
    Shield (.word c s m sh) := by
  intro cut τ hτ
  obtain ⟨_,_,_,_,_,_,ha,_,has,rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  exact ⟨h cut _ ha, fun i => hs i cut _ (has i)⟩

private theorem shell {σ c κ e m nums as} (h : Shield (L := L) e)
    (hc : ∀ i, Record (as i)) : Shield (.shell σ c κ e m nums as) := by
  intro cut τ hτ
  obtain ⟨_,_,_,_,_,_,ha,_,has,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  exact ⟨h cut _ ha, fun i => hc i cut _ (has i)⟩

private structure Ledger {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Record (e.ord i)
  pend : ∀ i, Shield (e.pend i)
  atom : ∀ i, Record (e.atom i)

private structure Intermediate {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Shield (e.ord i)
  pend : ∀ i, Shield (e.pend i)
  atom : ∀ i, Record (e.atom i)

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : CExP Y}
    (h : Ledger e) : Intermediate (e.pass P k) := by
  have accepted (x : Weak.AccIx P Y.st) : Shield (cshellEx P k e x) :=
    shell (offd (h.ord _).shield) (fun _ => h.atom _)
  have seed (s : Weak.Seed P Y.st) : Shield (cseedEx P k e s) := by
    obtain ⟨⟨i, κ⟩, _⟩ := s
    cases κ
    · exact (h.ord i).shield
    · exact (pinch (h.ord i)).shield
    · exact offd (h.ord i).shield
    · exact (closed (fun _ => rfl)).shield
    · exact (h.ord i).shield
  have work (w : Weak.Word P Y.st) : Shield (cwordEx P k e w) :=
    word (seed _) (fun _ => accepted _)
  constructor
  · rintro (i | w)
    · exact pass_note _ (h.ord _).shield
    · exact pass_note _ (work _)
  · rintro ((q | i | w | w) | z)
    · exact pass_note _ (h.pend _)
    · exact pass_note _ (closed (fun _ => rfl)).shield
    · exact pass_note _ (work _)
    · exact pass_note _ (word (h.pend _) (fun _ => accepted _))
    · exact pass_note _ (word (closed (fun _ => rfl)).shield (fun _ => accepted _))
  · rintro (a | i)
    · exact note _ (h.atom _)
    · exact note _ (pinch (h.ord _))

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z)
    (h : Intermediate e) : Ledger (e.step g) where
  ord := by
    rintro (i | q)
    · exact note _ (rotate _ (h.ord _))
    · exact note _ (rotate _ (h.pend _))
  pend _ := (note _ (rotate _ (h.pend _))).shield
  atom := by
    rintro (a | t)
    · exact note _ (h.atom _)
    · exact note _ (closed (fun _ => rfl))

private theorem run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, Ledger (texCAt F γ ω L j)
  | 0 => by
    constructor
    · intro i; exact note _ (closed (fun _ => rfl))
    · intro i; exact (note _ (closed (fun _ => rfl))).shield
    · intro i; exact note _ (closed (fun _ => rfl))
  | j+1 => step _ (pass _ j (run F γ ω L j))

theorem physical {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) : Ready τ := by
  have hs : Shield (texShellAtC F γ ω L j i t) :=
    shell (offd ((run F γ ω L j).ord _).shield) (fun _ => closed (fun _ => rfl))
  exact hs cut τ hτ

end QAEncoder.Launch
