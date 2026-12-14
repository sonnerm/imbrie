import imbrie.QLShell
import imbrie.I1MSupp
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPShell
import imbrie.I1RPVal
import imbrie.I1JPass
import imbrie.I1RPAcc

/-! # QLPass · values through one weak pass: the operators the pass builds (Lemma RL (iv), stage 2a)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §2.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv); `I1RP_log.md` P-1 rows 13–16 (what the values read).
The pass `I1JPass.cpass P Y lng` builds its operators from: the capped shells `Â_t` (`Weak.Ahat`), their sums
`Â_g` (`Weak.Aghat`), the residual `R_g = g^off + [Â_g, D]` of a short principal (`I1JPass.R`) and nested
commutators `[Â_{t_m}, … [Â_{t_1}, F₀]]` (`I1JPass.nest`).

* `ValIn P P' K K' e`: **the value hypotheses of one pass** on two states with the same names inside `K′`
  (`e : LocIso K′ Y Y′`): equal values inside `K′`; `SameVal`; records and atoms supported on their bookings;
  every atom meeting `K` lies in `K′` (`AllClos`, both states); the same factor `rq` for the principals booked
  inside `K`.
* `Ahat_shellE`, `Ahat_eAccK`: the capped shells of a principal booked inside `K` correspond along
  `I1RPShell.shellE`, `I1RPAcc.eAccK` (the correspondences used by `I1RPPass.passIsoC`) with **equal operators**.
* `Aghat_eq`: `Â_g′ = Â_g` (all accepted shells of `g`; their connectors lie in `K′`).
* `comm_D_eq`: `[A, D′] = [A, D]` for `A` supported inside `K` (`D` is the sum of all atoms: the atoms outside `K′`
  do not meet `K` and commute with `A`).
* **`R_eq`**: the residual of a short principal whose base `I(B_g)` lies in `K`.
* `nest_eq`: nested commutators with equal shells.
* `allClos_of_diam`: `AllClos` from a bound on the diameter of the support of every atom. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QLPass

open MBL ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPShell I1RPVal I1JPass QLShell

variable {L : ℕ}

/-! ## The value hypotheses of one pass -/

/-- **The value hypotheses of one pass** (`K` the inner set, `K′` the outer one). -/
structure ValIn (P P' : Params) (K : Finset (Fin L)) {K' : Finset (Fin L)} {Y Y' : GState L}
    (e : LocIso K' Y Y') : Prop where
  val : ValAgree e
  sv : SameVal P P'
  osup : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op
  asup : ∀ j, MFI.SupportedOn (Y.st.part.phys (Y.st.atom j).book) (Y.st.atom j).op
  asup' : ∀ j, MFI.SupportedOn (Y'.st.part.phys (Y'.st.atom j).book) (Y'.st.atom j).op
  clos : AllClos K K' Y
  clos' : AllClos K K' Y'
  rq : ∀ g : OSub K' Y, Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
    P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

theorem allClos_mono {S S0 K' : Finset (Fin L)} {Y : GState L} (h : AllClos S K' Y) (hS : S0 ⊆ S) :
    AllClos S0 K' Y := by
  intro j ⟨s, hs⟩
  rw [Finset.mem_inter] at hs
  exact h j ⟨s, Finset.mem_inter.2 ⟨hs.1, hS hs.2⟩⟩

/-- **Atoms of diameter at most `r`**: the support of every atom lies in an interval of `r + 1` sites. -/
def AllDiam (r : ℕ) (Y : GState L) : Prop :=
  ∀ j, ∀ x ∈ aSupp Y j, ∀ y ∈ aSupp Y j, y.val ≤ x.val + r

theorem allClos_of_diam {r : ℕ} {K K' : Finset (Fin L)} {Y : GState L} (hd : AllDiam r Y)
    (hK : ∀ x ∈ K, ∀ y : Fin L, y.val ≤ x.val + r → x.val ≤ y.val + r → y ∈ K') : AllClos K K' Y := by
  intro j ⟨x, hx⟩ y hy
  rw [Finset.mem_inter] at hx
  have hxs : x ∈ aSupp Y j := Finset.mem_union_left _ hx.1
  exact hK x hx.2 y (hd j x hxs y hy) (hd j y hy x hxs)

theorem supp_mono {S T : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (hST : S ⊆ T) :
    MFI.SupportedOn T A :=
  fun j hj Q => h j (fun hS => hj (hST hS)) Q

/-! ## The shells -/

section Shells
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

/-- **The capped shells of a principal booked inside `K` correspond with equal operators.** -/
theorem Ahat_shellE (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (h : ValIn P P' K e) (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
    (t : {t // t ∈ Weak.shells Y.st g.1}) :
    Weak.Ahat P' Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 = Weak.Ahat P Y.st g.1 t.1 := by
  obtain ⟨u, h1, h2⟩ := shellE_val e hb hb' hcl hcl' g hg t
  rw [h1, h2]
  exact Ahat_eq e h.val hm h.sv hb hb' g (h.osup g.1) (allClos_mono h.clos hg) (allClos_mono h.clos' hg)
    (win_eq e h.sv g (h.rq g hg)) u (by rw [← h1]; exact (mem_shells_iff _ _ _).1 t.2)

/-- **`Â_g′ = Â_g`** for a principal booked inside `K`. -/
theorem Aghat_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (h : ValIn P P' K e) (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    Weak.Aghat P' Y'.st (e.eo g).1 = Weak.Aghat P Y.st g.1 := by
  unfold Weak.Aghat Weak.acc
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort (Weak.shells Y.st g.1),
    ← Finset.sum_coe_sort (Weak.shells Y'.st (e.eo g).1)]
  symm
  apply Fintype.sum_equiv (shellE e hb hb' hcl hcl' g hg)
  intro t
  obtain ⟨-, -, -, h4⟩ := shellE_data (P := P) (P' := P') e hm hb hb' hcl hcl' g hg t
  rw [Ahat_shellE e hm hb hb' hcl hcl' h g hg t]
  by_cases ha : Weak.Accepted P Y.st g.1 t.1
  · simp only [ha, h4.2 ha, ↓reduceIte]
  · simp only [ha, mt h4.1 ha, ↓reduceIte]

/-- The capped shells are supported on the first layer of the principal. -/
theorem Aghat_supp (P : Params) (hb : Book Y)
    (hos : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op)
    (g : Y.st.ord.idx) :
    MFI.SupportedOn (Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g).book)) (Weak.Aghat P Y.st g) := by
  unfold Weak.Aghat
  apply IntervalAverage.SupportedOn.sum'
  intro t ht
  have hts : t ∈ Weak.shells Y.st g := (Finset.mem_filter.1 ht).1
  have hc : ∀ j ∈ t.conns, PV.IsIval (Y.st.atom j).book := by
    intro j hj
    have hcn := conn_of_admQ ((mem_shells_iff _ _ _).1 hts) j hj
    exact (hb.pos j (conn_meets (hb.ord g) hcn).1).2
  have hA := I1MSupp.A_supp P t (hb.ord g) (hos g) hc
  have hA' := supp_mono hA (Y.st.part.phys_mono (I1MSupp.tBook_sub_layer (hb.ord g) hts))
  unfold Weak.Ahat
  exact fun j hj Q => (hA' j hj Q).smul_right _

end Shells

/-! ## The commutator with the reference -/

section Ref
variable {K' : Finset (Fin L)} {Y Y' : GState L}

theorem comm_D_sub {S : Finset (Fin L)} (Z : GState L)
    (hs : ∀ j, MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op)
    (hc : AllClos S K' Z) {A : Op L} (hA : MFI.SupportedOn S A) :
    PX.comm A Z.st.D = ∑ j : ASub K' Z, PX.comm A (Z.st.atom j.1).op := by
  unfold State.D PX.comm
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j => aSupp Z j ⊆ K')) ?_).symm
    (Finset.sum_subtype _ (fun x => by simp) _)
  intro j _ hj
  have hnp : ¬ aSupp Z j ⊆ K' := by simpa using hj
  have hdis : Disjoint S (Z.st.part.phys (Z.st.atom j).book) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hnp (hc j ⟨s, Finset.mem_inter.2 ⟨hs2, hs1⟩⟩)
  have hcm := BoundedMBL.commute_supported_disjoint hA (hs j) hdis
  rw [hcm.eq, sub_self]

/-- **`[A, D′] = [A, D]`** for `A` supported on a set `S` all of whose atoms lie in `K′`. -/
theorem comm_D_eq {S : Finset (Fin L)} (e : LocIso K' Y Y') (hv : ValAgree e)
    (hs : ∀ j, MFI.SupportedOn (Y.st.part.phys (Y.st.atom j).book) (Y.st.atom j).op)
    (hs' : ∀ j, MFI.SupportedOn (Y'.st.part.phys (Y'.st.atom j).book) (Y'.st.atom j).op)
    (hc : AllClos S K' Y) (hc' : AllClos S K' Y') {A : Op L} (hA : MFI.SupportedOn S A) :
    PX.comm A Y'.st.D = PX.comm A Y.st.D := by
  rw [comm_D_sub Y hs hc hA, comm_D_sub Y' hs' hc' hA]
  have key : ∀ (i1 : Fintype (ASub K' Y')) (i2 : Fintype (ASub K' Y)),
      (@Finset.univ _ i1).sum (fun j' : ASub K' Y' => PX.comm A (Y'.st.atom j'.1).op) =
        (@Finset.univ _ i2).sum (fun j : ASub K' Y => PX.comm A (Y.st.atom j.1).op) := by
    intro i1 i2
    exact Fintype.sum_equiv e.ea.symm _ _ (fun j' => by
      have h2 := hv.atom (e.ea.symm j')
      rw [Equiv.apply_symm_apply] at h2
      rw [h2])
  exact key _ _

end Ref

/-! ## The residual of a short principal -/

section Res
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

theorem goff_eq (e : LocIso K' Y Y') (hv : ValAgree e) (g : OSub K' Y) :
    Weak.goff Y'.st (e.eo g).1 = Weak.goff Y.st g.1 := by
  unfold Weak.goff Weak.gd; rw [hv.ord g]

/-- **The residual of a principal whose base lies in `K`** (refused on both sides, or short on both). -/
theorem R_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (h : ValIn P P' K e) (g : OSub K' Y)
    (hbase : Y.st.part.phys (Weak.base Y.st g.1) ⊆ K) (hl : lng' (e.eo g).1 ↔ lng g.1) :
    R P' Y'.st lng' (e.eo g).1 = R P Y.st lng g.1 := by
  unfold R
  by_cases hlg : lng g.1
  · simp only [hlg, hl.2 hlg, ↓reduceIte]
    exact h.val.ord g
  · simp only [hlg, mt hl.1 hlg, ↓reduceIte]
    have hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K := (I1RPAcc.book_sub_base Y g.1).trans hbase
    have hlay : Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g.1).book) ⊆ K :=
      (Y.st.part.phys_mono (I1MSupp.layer_sub_base Y.st g.1)).trans hbase
    rw [goff_eq e h.val g, Aghat_eq e hm hb hb' hcl hcl' h g hg,
      comm_D_eq e h.val h.asup h.asup' (allClos_mono h.clos hlay) (allClos_mono h.clos' hlay) (Aghat_supp P hb h.osup g.1)]

end Res

/-! ## Nested commutators -/

/-- **Nested commutators with equal shells are equal.** -/
theorem nest_eq {P P' : Params} {X X' : State L} {lng : X.ord.idx → Prop} {lng' : X'.ord.idx → Prop}
    {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X lng) (w' : Fin m → AccIx P' X' lng')
    (h : ∀ i, Weak.Ahat P' X' (w' i).1.1 (w' i).1.2 = Weak.Ahat P X (w i).1.1 (w i).1.2) :
    nest P' X' lng' F₀ w' = nest P X lng F₀ w := by
  have e1 : ∀ (Q : Params) (Z : State L) (l : Z.ord.idx → Prop) (v : Fin m → AccIx Q Z l),
      nest Q Z l F₀ v =
        (List.ofFn fun i => Weak.Ahat Q Z (v i).1.1 (v i).1.2).foldl (fun Y A => PX.comm A Y) F₀ := by
    intro Q Z l v
    unfold nest
    have : (List.ofFn fun i => Weak.Ahat Q Z (v i).1.1 (v i).1.2) =
        (List.ofFn v).map (fun t => Weak.Ahat Q Z t.1.1 t.1.2) := by
      rw [List.map_ofFn]; rfl
    rw [this, List.foldl_map]
  rw [e1, e1]
  congr 2
  funext i
  exact h i

end QLPass
