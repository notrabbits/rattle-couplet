# Couplet for chip design

Couplet asks whether a contract allows two answers. A chip's spec can leave the same gap. This page is for
someone who knows Couplet and has never designed a chip.

## You have already specified a circuit

The [adder run](../reports/DOGFOOD.md) is chip design. A full adder is one of the first circuits a designer
learns, and the 4-bit adder is four of them in a row, each passing its carry to the next.

Its first contract described the sum and forgot the carry out. With every input bit false, a carry of
true or false both passed, so Couplet said COUPLET.

## A bug the answers don't show

Take a small calculator built for an FPGA, a chip you can rewire after it is made. The part that does the
arithmetic is called the ALU. It works on 6-bit numbers, from -32 to 31, and has two outputs: the answer,
and an overflow light that means "the true answer didn't fit".

-32 - 1 is -33, which doesn't fit. The circuit wraps around and shows 31. That much is normal, and it is
what the light is for. The light stays off.

Compared with a [proven reference][contract] on all 32,768 inputs, every answer matches. The light is wrong
on 2,048 of the 4,096 subtractions. Half of those are wrapped answers with no warning. The other half are
right answers with the light on. You can [check that yourself][steps].

Now suppose the contract described the answer and forgot the light. This circuit would meet it. So would
a correct one. It is the forgotten carry again.

## Who checks what

| Question | What answers it |
|---|---|
| Does the contract allow only one answer? | Couplet |
| Does the reference meet the contract? | A proof, checked by AnTT |
| Does the circuit match the reference? | A comparison, outside Couplet |

Couplet checks the promise. It never sees the circuit. The other two rows only mean as much as the first.

## What has been tried

- The adder contracts ran through Couplet: two COUPLETs, then two ONE-LINERs once tightened.
- The calculator's ALU has a contract and a reference, written in AnTT. AnTT checked that the reference meets
  the contract ([`alu_right`]), that only one answer does ([`one_answer`]), and that a contract silent about
  the light lets both the wrong light and the right one pass ([`two_answers`]).
- Couplet has not run on that ALU yet. COUPLET for the silent contract is what we expect, not a result.

[contract]: https://github.com/bofadesium/rattle-couplet-fpga/blob/008bd988819b335f5c7685ef50071c3543263703/fpga/lab9/spec/src/Lib.antt
[steps]: https://github.com/bofadesium/rattle-couplet-fpga/blob/fpga-lab9/fpga/lab9/README.md#check-the-numbers-yourself
[`alu_right`]: https://github.com/bofadesium/rattle-couplet-fpga/blob/008bd988819b335f5c7685ef50071c3543263703/fpga/lab9/spec/src/Lib.antt#L137-L152
[`one_answer`]: https://github.com/bofadesium/rattle-couplet-fpga/blob/008bd988819b335f5c7685ef50071c3543263703/fpga/lab9/spec/src/Lib.antt#L164-L173
[`two_answers`]: https://github.com/bofadesium/rattle-couplet-fpga/blob/008bd988819b335f5c7685ef50071c3543263703/fpga/lab9/spec/src/Lib.antt#L200-L210
