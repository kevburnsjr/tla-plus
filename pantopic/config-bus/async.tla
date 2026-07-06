-------------------------------- MODULE simple ---------------------------------

EXTENDS Integers, TLC, Sequences, FiniteSets
CONSTANTS Clients, Keys, LimitAcquire, LimitRefresh, NULL, TTL

Symmetry == Permutations(Keys) \union Permutations(Clients)

(*--fair algorithm simple
variables
    running = Clients,
    epoch   = 0,
    store   = [k \in Keys |-> NULL],
    leases  = [c \in Clients |-> [
        exp     |-> NULL,
        keys    |-> {},
        acquire |-> 0,
        refresh |-> 0
    ]],
    leaseExp = [c \in Clients |-> NULL];

define
    KeysAvailable == {k \in Keys: store[k] = NULL}
    ExpiredLeases == {c \in Clients: leases[c].exp # NULL /\ leases[c].exp <= epoch}
end define;

process client \in Clients
variables
    in = <<>>,
    resp = NULL;
begin
    Client:
        either \* Lease Acquire
            if leases[self].exp = NULL /\ wants # {} /\ leases[self].acquire < LimitAcquire then
                leases[self] := [
                    exp     |-> epoch + TTL,
                    acquire |-> @.acquire + 1,
                    refresh |-> 0
                ] @@ leases[self];
                lease_manager.in := Append(@,[
                    type   |-> "Acquire",
                    client |-> self,
                    exp    |-> epoch + TTL,
                ])
            end if;
        or \* Key Acquire
            if leases[self].exp # NULL then
                with k \in wants \intersect KeysAvailable do
                    store[k] := self;
                    leases[self] := [
                        keys |-> @.keys \union {k}
                    ] @@ leases[self];
                    wants := wants \ {k};
                end with;
            end if;
        or \* Lease Refresh
            if leases[self].exp # NULL /\ leases[self].refresh < LimitRefresh then
                store.in := Append(@, [
                    type   |-> "FetchLease",
                    client |-> self,
                ])
                await in # <<>>;
                resp := Head(in);
                in := Tail(in);
                lease_manager.in := Append(@, [
                    type    |-> "Refresh",
                    client  |-> self,
                    created |-> msg.created,
                    epoch   |-> msg.epoch,
                ])
                await in # <<>>;
                resp := Head(in);
                in := Tail(in);
                if resp.exp
            end if;
        or \* Lease Revoke
            if leases[self].exp # NULL /\ wants = {} then
                store := [b \in leases[self].keys |-> NULL] @@ store;
                lease_manager.in := Append(@,[
                    type   |-> "Revoke",
                    client |-> self, 
                    exp    |-> leases[self].exp,
                ])
                leases[self] := [
                    exp     |-> NULL,
                    keys    |-> {}
                ] @@ leases[self];
            end if;
        end either;
        if leases[self].exp # NULL \/ (wants # {} /\ leases[self].acquire < LimitAcquire) then
            goto Client;
        else
            running := running \ {self};
        end if;
end process;

process clock = "clock"
variable
    prev = NULL,
    tick = 0
begin
    Tick:
        epoch := epoch + 1;
        if ExpiredLeases # {} then
            \* Lease Expire
            store := [k \in UNION {leases[c].keys: c \in ExpiredLeases} |-> NULL] @@ store;
            leases := [c \in ExpiredLeases |-> [
                exp     |-> NULL,
                keys    |-> {}
            ] @@ leases[c]] @@ leases;
        end if;
        if prev # leases then
            prev := leases;
            tick := 0;
        else
            tick := tick +1;
        end if;
        if running # {} then
            if tick > TTL then
                await leases # prev \/ running = {};
            end if;
            goto Tick;
        end if;
end process;

process store = "store"
variable
    in = <<>>
begin
    Receive:
        await in # <<>> \/ running = {}
        if running # {} then
            goto Receive;
        end if;
end process;

process lease_manager = "lease_manager"
variable
    in = <<>>
begin
    Receive:
        await in # <<>> \/ running = {}
        if running # {} then
            goto Receive;
        end if;
end process;

end algorithm;*)
\* BEGIN TRANSLATION (chksum(pcal) = "c23fcc4d" /\ chksum(tla) = "2a8f2cc1")
VARIABLES running, epoch, store, leases, pc

(* define statement *)
KeysAvailable == {k \in Keys: store[k] = NULL}
ExpiredLeases ==
  {c \in Clients: leases[c].exp /= NULL /\ leases[c].exp <= epoch}

VARIABLES wants, prev, tick

vars == << running, epoch, store, leases, pc, wants, prev, tick >>

ProcSet == ( Clients ) \union { "clock" }

Init ==
  (* Global variables *)
  /\ running = Clients
  /\ epoch = 0
  /\ store = [k \in Keys |-> NULL]
  /\ leases =
       [c \in Clients |->
         [ exp |-> NULL, keys |-> {}, acquire |-> 0, refresh |-> 0 ]
       ]
  (* Process client *)
  /\ wants \in [Clients -> SUBSET Keys]
  (* Process clock *)
  /\ prev = NULL
  /\ tick = 0
  /\ pc = [self \in ProcSet |-> CASE self \in Clients -> "Client"
                                [] self = "clock" -> "Tick"]

Client(self) ==
  /\ pc[self] = "Client"
  /\ \/ /\ IF leases[self].exp = NULL /\ wants[self] /= {} /\
               leases[self].acquire < LimitAcquire
           THEN /\ leases' =
                     [leases EXCEPT
                     ![self] =
                     [ exp |-> epoch + TTL,
                         acquire |-> @.acquire + 1,
                         refresh |-> 0
                       ] @@
                       leases[self]]
           ELSE /\ TRUE
                /\ UNCHANGED leases
        /\ UNCHANGED << store, wants >>
     \/ /\ IF leases[self].exp /= NULL
           THEN /\ \E k \in wants[self] \intersect KeysAvailable:
                     /\ store' = [store EXCEPT ![k] = self]
                     /\ leases' =
                          [leases EXCEPT
                          ![self] =
                          [ keys |-> @.keys \union { k } ] @@ leases[self]]
                     /\ wants' = [wants EXCEPT ![self] = wants[self] \ { k }]
           ELSE /\ TRUE
                /\ UNCHANGED << store, leases, wants >>
     \/ /\ IF leases[self].exp /= NULL /\ leases[self].refresh < LimitRefresh
           THEN /\ leases' =
                     [leases EXCEPT
                     ![self] =
                     [ exp |-> epoch + TTL, refresh |-> @.refresh + 1 ] @@
                       leases[self]]
           ELSE /\ TRUE
                /\ UNCHANGED leases
        /\ UNCHANGED << store, wants >>
     \/ /\ IF leases[self].exp /= NULL /\ wants[self] = {}
           THEN /\ store' = [b \in leases[self].keys |-> NULL] @@ store
                /\ leases' =
                     [leases EXCEPT
                     ![self] =
                     [ exp |-> NULL, keys |-> {} ] @@ leases[self]]
           ELSE /\ TRUE
                /\ UNCHANGED << store, leases >>
        /\ wants' = wants
  /\ IF leases'[self].exp /= NULL \/
         ( wants'[self] /= {} /\ leases'[self].acquire < LimitAcquire )
     THEN /\ pc' = [pc EXCEPT ![self] = "Client"]
          /\ UNCHANGED running
     ELSE /\ running' = running \ { self }
          /\ pc' = [pc EXCEPT ![self] = "Done"]
  /\ UNCHANGED << epoch, prev, tick >>

client(self) == Client(self)

Tick ==
  /\ pc["clock"] = "Tick"
  /\ epoch' = epoch + 1
  /\ IF ExpiredLeases /= {}
     THEN /\ store' =
               [k \in UNION {leases[c].keys: c \in ExpiredLeases} |-> NULL
                 ] @@
                 store
          /\ leases' =
               [c \in ExpiredLeases |->
                   [ exp |-> NULL, keys |-> {} ] @@ leases[c]
                 ] @@
                 leases
     ELSE /\ TRUE
          /\ UNCHANGED << store, leases >>
  /\ IF prev /= leases' THEN /\ prev' = leases'
                             /\ tick' = 0 ELSE /\ tick' = tick + 1
                                               /\ prev' = prev
  /\ IF running /= {}
     THEN /\ IF tick' > TTL
             THEN /\ leases' /= prev' \/ running = {}
             ELSE /\ TRUE
          /\ pc' = [pc EXCEPT !["clock"] = "Tick"]
     ELSE /\ pc' = [pc EXCEPT !["clock"] = "Done"]
  /\ UNCHANGED << running, wants >>

clock == Tick

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating ==
  /\ \A self \in ProcSet: pc[self] = "Done"
  /\ UNCHANGED vars

Next == clock \/ ( \E self \in Clients: client(self) ) \/ Terminating

Spec ==
  /\ Init /\ [][Next]_vars
  /\ WF_vars(Next)

Termination == <>( \A self \in ProcSet: pc[self] = "Done" )

\* END TRANSLATION
LeasesAlwaysExpireEventually == []<>( \A c \in Clients: leases[c].exp = NULL )

================================================================================