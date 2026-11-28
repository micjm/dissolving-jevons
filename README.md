# Jevons after launch

Recently I got nerd-sniped by [Garry Tan’s conversation with Ramp co-founder Eric Glyman](https://podcasts.apple.com/us/podcast/how-to-build-the-future-eric-glyman-co-ceo-of-ramp/id1236907421?i=1000802730637). Looking at two months of AI spending, Glyman said that “Jevons paradox broke.” I got stuck on the word *broke*. What does Jevons’s paradox actually say, and which part was supposed to be surprising?

I came to this with a bachelor’s degree in economics from an unranked university and a recent reading of Everett Rogers’s [*Diffusion of Innovations*](https://www.goodreads.com/en/book/show/134781.Diffusion_of_Innovations). Well, half a reading. I put it down halfway through. The part that stuck was the S-curve: a few people try something, they bring others in, and eventually there aren’t many people left to reach.

Jevons’s original puzzle was about coal: more efficient engines could mean burning **more coal in total**, not less. The AI version I keep hearing is about dollars: if the work gets cheaper, can sellers earn more? Early on the S-curve, that didn’t strike me as much of a paradox. A cheaper tool might cut my bill and also get someone else to sign up today instead of next year. The question was whether those extra customers *could* outweigh my smaller bill, or whether, under some conditions, they *had to*.

I used Astra 6.2 and Opus 5.5 on subscription plans, passing arguments from one to the other. My part was asking for simpler models and pinning down the premises; the agents did the math. We settled on a word-of-mouth model where experience cuts costs, prices follow costs, and buyers decide both *when to adopt* and *how much to use*.

The answer was *had to*, over a specific range. Even small cost gains can suffice. If adoption reaches the calculated launch threshold by the time half the market has adopted, revenue is higher on every date from that threshold through 50% adoption **than it would have been at the unchanged price**. That’s a comparison between two possible worlds, not a prediction that next month’s revenue will beat this month’s. It’s the sense in which the spending paradox dissolves here, not a verdict on Ramp’s two months of data.

Once the argument was settled, I handed it to Agent Duel to turn it into a Lean proof, using only Gemini 4 Neon and Astra 6.2. My recollection is that Astra won most rounds; the [turn-by-turn summary](AGENT_DUEL.md) records what each round produced. The rest of this README is AI-generated, with my feedback to keep it concise.

## The model in plain language

Compare the same technology in two worlds. In one, the price falls as adoption spreads. In the other, it stays at the launch price. Compare what everyone spends **on the same date**.

## Seven premises

1. **People adopt by word of mouth.** New users hear about the technology from existing users. As the market fills up, fewer people are left to reach.
2. **Experience cuts costs.** Each time the number of users doubles, the cost per unit falls by the same percentage, less than half.
3. **Savings reach buyers.** In the falling-price world, a given percentage cut in unit cost brings the same percentage cut in price.
4. **A lower price brings buyers in sooner.** Even a small price cut speeds up adoption.
5. **Individual spending can still fall.** A buyer uses at least as much at the lower price, but not enough extra to cancel the saving. Their bill for the same period is smaller.
6. **Both worlds start alike.** They start with the same users and the same price. Cost savings begin with the first adopters, not after the product is already widespread.
7. **There is room for adoption to grow.** The model gives a launch threshold: a multiple of the starting number of users, calculated from how costs, adoption and usage respond. In the falling-price world, that threshold is reached by the time half the market has adopted.

## Conclusion: where Jevons’s paradox dissolves

**From the launch threshold through 50% adoption, the world with the lower price spends more in total on every date, even though each buyer spends less.** There is no contradiction: lower prices bring enough buyers in sooner that their combined smaller bills exceed the total at the unchanged price. This is a claim about spending, not physical resource use; the guarantee does not extend past 50% adoption.

## What the Lean proof establishes

Lean is a program that checks each step of a mathematical proof. It verified that the model’s equations imply this result throughout the stated range, not just in simulated examples. It does not establish that any particular market follows those equations. [Proofs and verification details](NOTES.md).
