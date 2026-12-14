import imbrie.QCurrentTailSupport

/-!
# Pending-record support at a later coefficient position

A pending record's leaves need not cover its current extent. The
existing pending cover invariant explicitly retains an origin
alternative. The top declaration of its tree does cover the current
extent: it is the creation booking, transported by subsequent
rebookings. This file proves that invariant from the actual constructors.

When the historical pending tree is embedded in an ordinary root, the
existing full node-cover theorem at that root identifies the top
declaration's cells with the leaf cells. Therefore every labelled
operator of that historical pending record is supported in the cells
of the embedded coefficient. No new origin-retirement or one-cell
assumption is required for this support statement.

The occurrence-path identification and the passivity of small pending
coefficients remain separate assertions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTC
  QUBxTree QUTreeCover QPBXTCCover

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- Sites of the top creation declaration. Splits preserve that
declaration; list nodes do not have a coefficient declaration. -/
def anchorSites : AT → Finset ℕ
  | .leaf _ _ _ iv => iv
  | .word _ _ iv _ _ _ => iv
  | .split _ y => anchorSites y
  | _ => ∅

/-- Every booked cell of a record meets its top creation declaration.
This includes the whole extent of each pending record. -/
structure AnchorCover {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, ∀ c ∈ (Y.st.ord.entry i).book,
    Hit Y.st.part (anchorSites (T.ord i)) c
  pend : ∀ q, ∀ c ∈ (Y.st.pend.entry q).base,
    Hit Y.st.part (anchorSites (T.pend q)) c

section Pass
variable (P : Params) {Y : GState L} {T : Trees Y}

/-- A pass either keeps the top declaration or declares the exact
booking of the new record. -/
theorem anchorCover_pass (h : AnchorCover T) : AnchorCover (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact fun c hc => hit_sitesN Y.st _ hc
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact fun c hc => hit_sitesN Y.st _ hc
    · exact fun c hc => hit_sitesN Y.st _ hc
    · exact fun c hc => hit_sitesN Y.st _ hc
    · exact fun c hc => hit_sitesN Y.st _ hc

end Pass

/-- Rebooking and release preserve the top-declaration cover. Unlike
leaf cover, this requires only coarsening, with no retirement clause. -/
theorem anchorCover_step {Z : GState L} (g : GData Z) {T : Trees Z}
    (coarsen : Z.st.part.Refines g.out.st.part) (h : AnchorCover T) :
    AnchorCover (stepTrees g T) where
  ord := by
    rintro (i | q)
    · exact hit_rebook coarsen (h.ord i)
    · exact hit_rebook coarsen (h.pend q.1)
  pend q := hit_rebook coarsen (h.pend q.1)

theorem anchorCover_start (Y : GState L) : AnchorCover (startTrees Y) where
  ord := fun _ _ hc => hit_sitesN Y.st _ hc
  pend := fun _ _ hc => hit_sitesN Y.st _ hc

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- The actual run preserves top-declaration cover from every start. -/
theorem anchorCover_run (mono : StrictMono P.a) :
    ∀ j, AnchorCover (runTreesW P par D gate Y0 R0 j)
  | 0 => anchorCover_start Y0
  | j + 1 => anchorCover_step _
      (safeZ_isGated P par D gate mono _ _).strong.coarsen
      (anchorCover_pass P (anchorCover_run mono j))

end Run

section ActualRun
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- Top-declaration cover on the canonical run; no unit-box premise is
needed for this purely constructive invariant. -/
theorem anchorCover_runTrees
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (ω : Disorder) (L j : ℕ) : AnchorCover (runTrees F γ ω L j) :=
  anchorCover_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par)
    (SH.withRq_valid F.bp legal.valid).a_mono j

end ActualRun

/-- Full node cover converts a hit of the top declaration into a hit
of an actual leaf. The full cover is read at the later ordinary root. -/
theorem anchor_hit_of_node_cover {Q : Partition L} {c : Fin Q.n} :
    ∀ t : AT, NT Q t → Hit Q (anchorSites t) c → Hit Q (lsites t) c
  | .leaf .., _, hit => hit
  | .word _ _ _ _ s g, node, hit => by
      obtain ⟨x, hxc, hx⟩ := hit
      obtain ⟨y, hy, _, ly, same⟩ := node.1.2 x hx
      have eq : Q.cellOf ⟨y, ly⟩ = c := same.symm.trans (Q.cellOf_eq hxc)
      refine ⟨⟨y, ly⟩, ?_, hy⟩
      rw [← eq]
      exact Q.mem_cellOf _
  | .gnil, _, hit => by simp [Hit, anchorSites] at hit
  | .gcons .., _, hit => by simp [Hit, anchorSites] at hit
  | .cnil, _, hit => by simp [Hit, anchorSites] at hit
  | .ccons .., _, hit => by simp [Hit, anchorSites] at hit
  | .split _ y, node, hit => anchor_hit_of_node_cover y node hit

/-- A historical booking is supported in the later leaf-cell set once
its top-declaration cover and that later node cover are available. -/
theorem booking_sub_treeSites_of_anchor {X Y : State L}
    {B : Finset (Fin X.part.n)} {T : AT}
    (coarsen : X.part.Refines Y.part)
    (cover : ∀ c ∈ B, Hit X.part (anchorSites T) c)
    (node : NT Y.part T) : X.part.phys B ⊆ treeSites Y T := by
  have leaves : ∀ c ∈ X.part.rebook Y.part B, Hit Y.part (lsites T) c :=
    fun c hc => anchor_hit_of_node_cover T node (hit_rebook coarsen cover c hc)
  exact (Partition.phys_subset_rebook X.part Y.part B).trans
    (booking_sub_treeSites (Partition.Refines.refl Y.part) leaves)

section ActualSupport
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- Every labelled operator of an actual historical pending record is
supported on the root cells of its literal coefficient occurrence.
Full node cover at the ordinary root supplies the previously missing
origin alternative; no retirement assumption is added. -/
theorem actual_pending_position_support
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {s j : ℕ} (earlier : s ≤ j)
    (i : (St F γ ω L j).ord.idx) (q : (St F γ ω L s).pend.idx) {p : List ℕ}
    (position : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p =
      some ((runTrees F γ ω L s).pend q)) :
    SuppL (cellSites (St F γ ω L j) (zcells F γ L ω j i p))
      ((texCAt F γ ω L s).pend q) := by
  have support := (lj2_texCAt legal unit L s).1.pend q
  have cover := (anchorCover_runTrees legal ω L s).pend q
  have node := (nGood_runTrees legal unit L j).ord i
  have inclusion := booking_sub_treeSites_of_anchor (bc_refines legal earlier) cover
    (NT.sub p _ _ node.2 position)
  unfold zcells
  rw [below_cells _ p _ position]
  exact support.mono inclusion

end ActualSupport

#print axioms anchorCover_runTrees
#print axioms booking_sub_treeSites_of_anchor
#print axioms actual_pending_position_support

end QRM7.QCurrentTail
