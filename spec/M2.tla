---- MODULE M2 ----
EXTENDS Integers, FiniteSets

CONSTANTS
  NP, Reqs, Writers, UnexpectedWriters,
  MaxOps, MaxGen, MaxTime,
  WS,           \* Function [Reqs -> SUBSET Writers]
  Policy,       \* "P0", "P1", "P2", "P3", "P4", "P5", "PO"
  T_hold, E_esc,
  Env,          \* "BOUNDED", "RETRYING", "UNBOUNDED"
  BA, BR, BF, K, C,
  ResetTrusted,
  AllowIdReuse,
  AllowUnexpectedWriter,
  AllowDupAck,
  AllowAckLoss,
  AllowFailSend,
  QuarantineLateAckReleases,
  Mutant        \* "NONE" or "M3" (and M1..M8 in Phase 2)

VARIABLES
  now, pstate, gen, owner, rstate,
  lowner, lcancel, deadline,
  ops, nOps,
  wlearned, wstopped, wwithhold,
  net, counted,
  lateWrites, strays,
  r2Violated, c1Violated,
  act

vars == <<now, pstate, gen, owner, rstate,
          lowner, lcancel, deadline,
          ops, nOps,
          wlearned, wstopped, wwithhold,
          net, counted,
          lateWrites, strays,
          r2Violated, c1Violated,
          act>>

UNDEF == "UNDEF"
UNDEF_TIME == -1
Pages == 0..(NP - 1)
AllWriters == Writers \cup UnexpectedWriters
Leases == [page : Pages, gen : 1..MaxGen]
Acks == [req : Reqs, page : Pages, gen : 1..MaxGen, writer : AllWriters]
MaxTotalOps == NP * MaxGen * MaxOps
OpIds == 1..MaxTotalOps

LB == IF Env = "UNBOUNDED" THEN 0 ELSE BA + BR + BF + K * C

Expected(l) == IF lowner[l] = UNDEF THEN {} ELSE WS[lowner[l]]
Out(l) == {o \in ops : o.page = l.page /\ o.gen = l.gen /\ o.st = "POSTED"}

Drained(l) ==
  IF Mutant = "M3"
  THEN counted[l] \cap Expected(l) # {}
  ELSE counted[l] = Expected(l) \/ \E w \in Expected(l) : wwithhold[<<w, l>>]

CanStillPost(w, l) ==
  /\ ~wstopped[<<w, l>>]
  /\ IF wlearned[<<w, l>>] = UNDEF_TIME THEN TRUE ELSE now <= wlearned[<<w, l>>] + BR

Quiet(l) ==
  /\ Out(l) = {}
  /\ \A w \in AllWriters : ~CanStillPost(w, l)

ReleasableRule(l) ==
  LET p == l.page IN
  IF Policy = "P0" THEN [ok |-> FALSE, just |-> "none"]
  ELSE IF Policy = "P1" THEN
    IF pstate[p] = "HELD" /\ now >= deadline[l]
    THEN [ok |-> TRUE, just |-> "timeout"]
    ELSE [ok |-> FALSE, just |-> "none"]
  ELSE IF Policy = "P2" THEN
    IF pstate[p] = "HELD" /\ Drained(l)
    THEN [ok |-> TRUE, just |-> "drain"]
    ELSE [ok |-> FALSE, just |-> "none"]
  ELSE IF Policy = "P3" THEN
    IF pstate[p] = "HELD" /\ Drained(l)
    THEN [ok |-> TRUE, just |-> "drain"]
    ELSE IF pstate[p] = "HELD" /\ now >= deadline[l]
    THEN [ok |-> TRUE, just |-> "timeout"]
    ELSE [ok |-> FALSE, just |-> "none"]
  ELSE IF Policy \in {"P4", "P5"} THEN
    IF (pstate[p] = "HELD" \/ (pstate[p] = "QUARANTINED" /\ QuarantineLateAckReleases)) /\ Drained(l)
    THEN [ok |-> TRUE, just |-> "drain"]
    ELSE [ok |-> FALSE, just |-> "none"]
  ELSE IF Policy = "PO" THEN
    IF pstate[p] = "HELD" /\ Quiet(l)
    THEN [ok |-> TRUE, just |-> "oracle"]
    ELSE [ok |-> FALSE, just |-> "none"]
  ELSE [ok |-> FALSE, just |-> "none"]

TPC ==
  IF Env = "UNBOUNDED" THEN TRUE
  ELSE
    /\ \A o \in ops : o.st = "POSTED" => (o.postedAt + BF + K * C > now)
    /\ \A l \in Leases :
         (lcancel[l] # UNDEF_TIME) =>
           \A w \in Expected(l) :
             (wlearned[<<w, l>>] = UNDEF_TIME /\ ~wstopped[<<w, l>>]) => (lcancel[l] + BA > now)

TypeOK ==
  /\ now \in 0..MaxTime
  /\ pstate \in [Pages -> {"FREE", "ALLOCATED", "HELD", "QUARANTINED"}]
  /\ gen \in [Pages -> 0..MaxGen]
  /\ owner \in [Pages -> Reqs \cup {"none"}]
  /\ rstate \in [Reqs -> {"IDLE", "ACTIVE", "CANCELLED", "DONE"}]
  /\ lowner \in [Leases -> Reqs \cup {UNDEF}]
  /\ lcancel \in [Leases -> ({UNDEF_TIME} \cup (0..MaxTime))]
  /\ deadline \in [Leases -> ({UNDEF_TIME} \cup (0..(MaxTime + T_hold)))]
  /\ ops \subseteq [id : OpIds, page : Pages, gen : 1..MaxGen,
                    writer : AllWriters, st : {"POSTED", "DONE", "KILLED"},
                    postedAt : 0..MaxTime, errored : BOOLEAN]
  /\ nOps \in 0..MaxTotalOps
  /\ wlearned \in [(AllWriters \X Leases) -> ({UNDEF_TIME} \cup (0..MaxTime))]
  /\ wstopped \in [(AllWriters \X Leases) -> BOOLEAN]
  /\ wwithhold \in [(AllWriters \X Leases) -> BOOLEAN]
  /\ net \in [Acks -> 0..2]
  /\ counted \in [Leases -> SUBSET AllWriters]
  /\ lateWrites \subseteq OpIds
  /\ strays \in Nat
  /\ r2Violated \in BOOLEAN
  /\ c1Violated \in BOOLEAN

Init ==
  /\ now = 0
  /\ pstate = [p \in Pages |-> "FREE"]
  /\ gen = [p \in Pages |-> 0]
  /\ owner = [p \in Pages |-> "none"]
  /\ rstate = [r \in Reqs |-> "IDLE"]
  /\ lowner = [l \in Leases |-> UNDEF]
  /\ lcancel = [l \in Leases |-> UNDEF_TIME]
  /\ deadline = [l \in Leases |-> UNDEF_TIME]
  /\ ops = {}
  /\ nOps = 0
  /\ wlearned = [wl \in AllWriters \X Leases |-> UNDEF_TIME]
  /\ wstopped = [wl \in AllWriters \X Leases |-> FALSE]
  /\ wwithhold = [wl \in AllWriters \X Leases |-> FALSE]
  /\ net = [a \in Acks |-> 0]
  /\ counted = [l \in Leases |-> {}]
  /\ lateWrites = {}
  /\ strays = 0
  /\ r2Violated = FALSE
  /\ c1Violated = FALSE
  /\ act = [action |-> "Init"]

Tick ==
  /\ now < MaxTime
  /\ TPC
  /\ now' = now + 1
  /\ act' = [action |-> "Tick"]
  /\ UNCHANGED <<pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Allocate(req, page) ==
  /\ rstate[req] = "IDLE"
  /\ pstate[page] = "FREE"
  /\ gen[page] < MaxGen
  /\ LET newGen == gen[page] + 1
         l == [page |-> page, gen |-> newGen]
     IN
     /\ gen' = [gen EXCEPT ![page] = newGen]
     /\ pstate' = [pstate EXCEPT ![page] = "ALLOCATED"]
     /\ owner' = [owner EXCEPT ![page] = req]
     /\ rstate' = [rstate EXCEPT ![req] = "ACTIVE"]
     /\ lowner' = [lowner EXCEPT ![l] = req]
     /\ counted' = [counted EXCEPT ![l] = {}]
     /\ act' = [action |-> "Allocate", args |-> [req |-> req, page |-> page]]
  /\ UNCHANGED <<now, lcancel, deadline, ops, nOps,
                 wlearned, wstopped, wwithhold, net,
                 lateWrites, strays, r2Violated, c1Violated>>

Submit(writer, page, g, fail) ==
  /\ g \in 1..MaxGen
  /\ g <= gen[page]
  /\ LET l == [page |-> page, gen |-> g] IN
     /\ lowner[l] # UNDEF
     /\ (writer \in WS[lowner[l]] \/ (AllowUnexpectedWriter /\ writer \in UnexpectedWriters))
     /\ ~wstopped[<<writer, l>>]
     /\ Cardinality({o \in ops : o.page = page /\ o.gen = g}) < MaxOps
     /\ IF wlearned[<<writer, l>>] = UNDEF_TIME THEN TRUE ELSE now <= wlearned[<<writer, l>>] + BR
     /\ (fail => AllowFailSend)
     /\ nOps < MaxTotalOps
     /\ ops' = ops \cup {[id |-> nOps + 1, page |-> page, gen |-> g,
                          writer |-> writer, st |-> "POSTED",
                          postedAt |-> now, errored |-> fail]}
     /\ nOps' = nOps + 1
     /\ wwithhold' = IF fail
                     THEN [wwithhold EXCEPT ![<<writer, l>>] = TRUE]
                     ELSE wwithhold
     /\ act' = [action |-> "Submit",
                args |-> [writer |-> writer, page |-> page, gen |-> g,
                          op_name |-> nOps + 1, fail |-> fail]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 wlearned, wstopped, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Complete(o) ==
  /\ o \in ops
  /\ o.st = "POSTED"
  /\ ops' = (ops \ {o}) \cup {[o EXCEPT !.st = "DONE"]}
  /\ lateWrites' = IF o.gen < gen[o.page] THEN lateWrites \cup {o.id} ELSE lateWrites
  /\ strays' = IF o.gen = gen[o.page] /\ pstate[o.page] = "FREE" THEN strays + 1 ELSE strays
  /\ act' = [action |-> "Complete", args |-> [op_name |-> o.id]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 nOps, wlearned, wstopped, wwithhold, net, counted,
                 r2Violated, c1Violated>>

Cancel(req) ==
  /\ rstate[req] = "ACTIVE"
  /\ rstate' = [rstate EXCEPT ![req] = "CANCELLED"]
  /\ LET affected == {p \in Pages : owner[p] = req /\ pstate[p] = "ALLOCATED"} IN
     /\ pstate' = [p \in Pages |->
          IF p \in affected
          THEN IF Policy = "P0" THEN "FREE" ELSE "HELD"
          ELSE pstate[p]]
     /\ lcancel' = [l \in Leases |->
          IF l.page \in affected /\ l.gen = gen[l.page]
          THEN now
          ELSE lcancel[l]]
     /\ deadline' = [l \in Leases |->
          IF l.page \in affected /\ l.gen = gen[l.page] /\ Policy # "P0"
          THEN now + T_hold
          ELSE deadline[l]]
     /\ r2Violated' = (r2Violated \/ (Policy = "P0" /\ affected # {}))
     /\ act' = [action |-> "Cancel", args |-> [req |-> req]]
  /\ UNCHANGED <<now, gen, owner, lowner, ops, nOps,
                 wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, c1Violated>>

Learn(writer, page, g) ==
  /\ g \in 1..MaxGen
  /\ LET l == [page |-> page, gen |-> g] IN
     /\ lcancel[l] # UNDEF_TIME
     /\ wlearned[<<writer, l>>] = UNDEF_TIME
     /\ (writer \in WS[lowner[l]] \/ (AllowUnexpectedWriter /\ writer \in UnexpectedWriters))
     /\ wlearned' = [wlearned EXCEPT ![<<writer, l>>] = now]
     /\ act' = [action |-> "Learn", args |-> [writer |-> writer, page |-> page, gen |-> g]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wstopped, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Quiesce(writer, page, g) ==
  /\ g \in 1..MaxGen
  /\ g <= gen[page]
  /\ LET l == [page |-> page, gen |-> g] IN
     /\ lowner[l] # UNDEF
     /\ (writer \in WS[lowner[l]] \/ (AllowUnexpectedWriter /\ writer \in UnexpectedWriters))
     /\ ~wstopped[<<writer, l>>]
     /\ ~wwithhold[<<writer, l>>]
     /\ \A o \in ops : (o.page = page /\ o.gen = g /\ o.writer = writer) => o.st # "POSTED"
     /\ (wlearned[<<writer, l>>] # UNDEF_TIME \/
         (lcancel[l] = UNDEF_TIME /\ \E o \in ops : o.page = page /\ o.gen = g /\ o.writer = writer))
     /\ wstopped' = [wstopped EXCEPT ![<<writer, l>>] = TRUE]
     /\ LET ack == [req |-> lowner[l], page |-> page, gen |-> g, writer |-> writer] IN
        net' = IF writer \in WS[lowner[l]]
               THEN [net EXCEPT ![ack] = IF @ < 2 THEN @ + 1 ELSE @]
               ELSE net
     /\ act' = [action |-> "Quiesce", args |-> [writer |-> writer, page |-> page, gen |-> g]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wwithhold, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Deliver(ack) ==
  /\ net[ack] > 0
  /\ net' = [net EXCEPT ![ack] = @ - 1]
  /\ LET l == [page |-> ack.page, gen |-> ack.gen]
         curLease == [page |-> ack.page, gen |-> gen[ack.page]]
         valid == /\ ack.gen = gen[ack.page]
                  /\ lowner[curLease] = ack.req
                  /\ ack.writer \in Expected(l)
                  /\ ack.writer \notin counted[l]
                  /\ pstate[ack.page] # "FREE"
     IN
     /\ counted' = IF valid
                   THEN [counted EXCEPT ![l] = @ \cup {ack.writer}]
                   ELSE counted
     /\ act' = [action |-> "Deliver", args |-> [ack |-> ack]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold,
                 lateWrites, strays, r2Violated, c1Violated>>

Lose(ack) ==
  /\ AllowAckLoss
  /\ net[ack] > 0
  /\ net' = [net EXCEPT ![ack] = @ - 1]
  /\ act' = [action |-> "Lose", args |-> [ack |-> ack]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Dup(ack) ==
  /\ AllowDupAck
  /\ net[ack] > 0
  /\ net[ack] < 2
  /\ net' = [net EXCEPT ![ack] = @ + 1]
  /\ act' = [action |-> "Dup", args |-> [ack |-> ack]]
  /\ UNCHANGED <<now, pstate, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Release(page, g) ==
  /\ pstate[page] \in {"HELD", "QUARANTINED"}
  /\ g = gen[page]
  /\ LET l == [page |-> page, gen |-> g]
         res == ReleasableRule(l)
     IN
     /\ res.ok
     /\ pstate' = [pstate EXCEPT ![page] = "FREE"]
     /\ LET justBad ==
              \/ (res.just = "drain" /\ counted[l] # Expected(l))
              \/ (res.just = "timeout" /\ (Env = "UNBOUNDED" \/ ~(T_hold > LB)))
              \/ (res.just = "immediate" /\ Policy # "P0")
              \/ (res.just = "oracle" /\ Policy # "PO")
        IN r2Violated' = (r2Violated \/ justBad)
     /\ act' = [action |-> "Release", args |-> [page |-> page, gen |-> g]]
  /\ UNCHANGED <<now, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, c1Violated>>

Timeout(page, g) ==
  /\ Policy \in {"P4", "P5"}
  /\ pstate[page] = "HELD"
  /\ g = gen[page]
  /\ LET l == [page |-> page, gen |-> g] IN
     /\ now >= deadline[l]
     /\ ~Drained(l)
     /\ pstate' = [pstate EXCEPT ![page] = "QUARANTINED"]
     /\ act' = [action |-> "Timeout", args |-> [page |-> page, gen |-> g]]
  /\ UNCHANGED <<now, gen, owner, rstate, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Fence(page, g) ==
  /\ Policy = "P5"
  /\ ResetTrusted
  /\ pstate[page] = "QUARANTINED"
  /\ g = gen[page]
  /\ LET l == [page |-> page, gen |-> g] IN
     /\ now >= deadline[l] + E_esc
     /\ ops' = {[o EXCEPT !.st = IF o.page = page /\ o.gen = g /\ o.st = "POSTED"
                                 THEN "KILLED" ELSE o.st] : o \in ops}
     /\ wstopped' = [wl \in AllWriters \X Leases |->
          IF wl[2] = l THEN TRUE ELSE wstopped[wl]]
     /\ pstate' = [pstate EXCEPT ![page] = "FREE"]
     /\ act' = [action |-> "Fence", args |-> [page |-> page, gen |-> g]]
  /\ UNCHANGED <<now, gen, owner, rstate, lowner, lcancel, deadline,
                 nOps, wlearned, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Finish(req) ==
  /\ rstate[req] = "ACTIVE"
  /\ \A p \in Pages :
       (owner[p] = req /\ pstate[p] = "ALLOCATED") => Drained([page |-> p, gen |-> gen[p]])
  /\ rstate' = [rstate EXCEPT ![req] = "DONE"]
  /\ pstate' = [p \in Pages |->
       IF owner[p] = req /\ pstate[p] = "ALLOCATED" THEN "FREE" ELSE pstate[p]]
  /\ act' = [action |-> "Finish", args |-> [req |-> req]]
  /\ UNCHANGED <<now, gen, owner, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Recycle(req) ==
  /\ AllowIdReuse
  /\ rstate[req] \in {"CANCELLED", "DONE"}
  /\ rstate' = [rstate EXCEPT ![req] = "IDLE"]
  /\ act' = [action |-> "Recycle", args |-> [req |-> req]]
  /\ UNCHANGED <<now, pstate, gen, owner, lowner, lcancel, deadline,
                 ops, nOps, wlearned, wstopped, wwithhold, net, counted,
                 lateWrites, strays, r2Violated, c1Violated>>

Next ==
  \/ Tick
  \/ \E r \in Reqs, p \in Pages : Allocate(r, p)
  \/ \E w \in AllWriters, p \in Pages, g \in 1..MaxGen, f \in BOOLEAN : Submit(w, p, g, f)
  \/ \E o \in ops : Complete(o)
  \/ \E r \in Reqs : Cancel(r)
  \/ \E w \in AllWriters, p \in Pages, g \in 1..MaxGen : Learn(w, p, g)
  \/ \E w \in AllWriters, p \in Pages, g \in 1..MaxGen : Quiesce(w, p, g)
  \/ \E a \in Acks : Deliver(a)
  \/ \E a \in Acks : Lose(a)
  \/ \E a \in Acks : Dup(a)
  \/ \E p \in Pages, g \in 1..MaxGen : Release(p, g)
  \/ \E p \in Pages, g \in 1..MaxGen : Timeout(p, g)
  \/ \E p \in Pages, g \in 1..MaxGen : Fence(p, g)
  \/ \E r \in Reqs : Finish(r)
  \/ \E r \in Reqs : Recycle(r)

Spec == Init /\ [][Next]_vars

\* Properties (Section 13.4)
R1 == lateWrites = {}
R2 == ~r2Violated
C1 == ~c1Violated
R3 ==
  Cardinality({p \in Pages : pstate[p] = "FREE"}) +
  Cardinality({p \in Pages : pstate[p] = "ALLOCATED"}) +
  Cardinality({p \in Pages : pstate[p] = "HELD"}) +
  Cardinality({p \in Pages : pstate[p] = "QUARANTINED"}) = NP

\* Profile helper for G0..G5 configs
WS_Single == [r \in Reqs |-> Writers]
====
