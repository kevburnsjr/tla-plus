run:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans spec.tla
	@../../bin/tlafmt --in-place spec.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config spec.cfg -workers auto -cleanup spec.tla

atomic:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans atomic.tla
	@../../bin/tlafmt --in-place atomic.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config atomic.cfg -workers auto -cleanup atomic.tla

simple:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans simple.tla
	@../../bin/tlafmt --in-place simple.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config simple.cfg -workers auto -cleanup simple.tla

simple-async:
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar pcal.trans async.tla
	@../../bin/tlafmt --in-place async.tla
	@java -XX:+UseParallelGC -cp ../../tla2tools.jar tlc2.TLC -config async.cfg -workers auto -cleanup async.tla
