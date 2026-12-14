import imbrie.QAEncoderCoordinates
import imbrie.QAEncoderFrontier
import imbrie.QAEncoderReach
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncG
import imbrie.QPBXTCLinkF3
import imbrie.QR3PPly
import imbrie.QXFinal3
import imbrie.QUY1Tree

/-!
# Antichain width of slotted rotation positions seeing one root cell

For one root cell, all slotted rotation positions reaching the cell form
at most two chains, even across different clocks.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPT2Cover QPBXT QPBXTC QPBXEncG QPBXTCLink QR3P QXFinal3 QUY1Tree

namespace QAEncoder
namespace Forks
private abbrev Path := List ℕ
variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => F3g Crec P q

/-- Allow the two operand clocks to be different. -/
def touching (X : State L) (a : LEx L) (d : ℕ) : Finset Path :=
  (ply_conjPos a []).filter (Seen X a d)

def Narrow (A : Finset Path) : Prop :=
  ∀ B ⊆ A, (∀ u ∈ B, ∀ v ∈ B, u <+: v → u = v) → B.card ≤ 2

theorem narrow (hγ : (F).InRange γ) {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t))
    (d : ℕ) : Narrow (touching (St F γ ω L j) τ.toL d) := by
  intro B hb hanti
  have hr : ∀ p ∈ B, ∃ V S z z' b, atP τ.toL p = some (.un (.conj V) S z z' b) :=
    fun p hp => at_rotation τ.toL [] p (atP_nil _) (mem_filter.mp (hb hp)).1
  obtain ⟨tp, ha, hm⟩ := Coordinates.tree_map hγ hf hτ B hr hanti
  have h := QXFinal.legal_X P.densityBound hγ
  obtain ⟨W, hw, hi, hp, hd⟩ := geometry_on h hf.1 hτ d B tp
    (fun _ hp => (mem_filter.mp (hb hp)).2) ha hm (fun p _ => Reach.inside h hf.1 hτ p)
  let root := QPBXY.rootT F γ L ω j i
  have hdis : (↑B : Set Path).PairwiseDisjoint (fun p => below root (tp p)) :=
    fun p hp v hv hne => below_disjoint _ (ha p hp v hv hne) (ha v hv p hp hne.symm)
  by_cases h1 : B.card ≤ 1
  · omega
  have hnext (u) (hu : u ∈ B) : ∃ v ∈ B, v ≠ u := by
    by_contra! he
    exact h1 (card_le_one.mpr fun v hv w hw => (he v hv).trans (he w hw).symm)
  have ht := QPLiveM.ply_le_two (lpos root) (leafCells root (rootCell (St F γ ω L j))) B
    (fun p => below root (tp p)) W (fun p _ => below_sub _ _) hdis hw hi
    (fun p h => hp p h (hnext p h)) d
  rwa [filter_true_of_mem hd] at ht

end Forks
end QAEncoder
